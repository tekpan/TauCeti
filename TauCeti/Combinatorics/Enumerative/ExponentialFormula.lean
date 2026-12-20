/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TauCeti.RingTheory.PowerSeries.Borel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.PowerSeries.Order
import TauCeti.Data.Nat.Factorial.Field
import TauCeti.Order.Partition.Finpartition
import TauCeti.Order.Partition.Surjection
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.PowerSeries.Trigonometric

/-!
# The exponential formula

The exponential generating function of a sequence `a : ℕ → R` with values in a `ℚ`-algebra is
the formal power series `egf a = ∑ aₙ Xⁿ / n!`. For a weight `c : ℕ → R` on block sizes, the
block-product sum `blockProductSum c n` is the sum, over all set partitions `P` of `Fin n`, of
`∏ B ∈ P.parts, c #B`.

The exponential formula expresses the block-product sum through the exponential generating
function `C = egf c`, provided `c 0 = 0`: the partitions with exactly `k` blocks contribute
`n! [Xⁿ] C^k / k!`, and `egf (blockProductSum c) = exp C`, where the exponential of a series
with constant coefficient `0` is the substitution `(PowerSeries.exp R).subst C`. Choosing the
weights counts labelled structures that split uniquely into connected pieces on the blocks of a
set partition, such as set partitions themselves, permutations by their cycles, or graphs by
their connected components.

The proof goes through ordered partitions. The coefficient of `Xⁿ` in a product `∏ᵢ egf (cᵢ)`,
multiplied by `n!`, is the sum over all maps `f : Fin n → ι` of `∏ᵢ cᵢ #(f⁻¹ {i})`, which is the
labelled product of exponential generating functions; it follows by induction on `n` from the
Leibniz rule, since differentiating `egf a` shifts `a`. When `c 0 = 0`, only surjective maps
contribute, and a surjection onto `Fin k` is a partition into `k` blocks with one of its `k!`
labellings (`Finpartition.factorial_mul_sum_prod_parts_eq_sum_prod_fiber`).

## Main declarations

* `TauCeti.egf`: the exponential generating function of a sequence. It is linear
  (`TauCeti.egf_add`, `TauCeti.egf_smul`), commutes with ring homomorphisms of `ℚ`-algebras
  (`RingHom.map_egf`), sends the constant sequence `1` to
  `PowerSeries.exp` (`TauCeti.egf_one`), and sends the binomial convolution `TauCeti.hurwitzMul`
  of two sequences to the product of their exponential generating functions
  (`TauCeti.egf_mul_egf`); in particular `egf b = egf a * exp` exactly when
  `b n = ∑ₖ (n choose k) a k` for all `n` (`TauCeti.egf_eq_egf_mul_exp_iff`).
  It also expresses `PowerSeries.cos` (`TauCeti.cos_eq_egf`) and `exp X + exp (-X)`
  (`TauCeti.exp_add_rescale_neg_one_exp_eq_egf`) as exponential generating functions.
* `TauCeti.mul_blockProductSum`: the derivative form of the exponential formula,
  `n h(n) = ∑ₖ (n choose k) k c(k) h(n − k)` for `h = blockProductSum c`.
* `TauCeti.blockProductSum`: the sum over the set partitions of `Fin n` of the products of the
  weights of the block sizes.
* `TauCeti.factorial_mul_coeff_prod_egf`: `n! [Xⁿ] ∏ᵢ egf (cᵢ)` is the sum over the maps
  `f : Fin n → ι` of `∏ᵢ cᵢ #(f⁻¹ {i})`.
* `TauCeti.factorial_mul_coeff_egf_pow`: if `c 0 = 0`, then `n! [Xⁿ] (egf c)^k` is `k!` times the
  sum over the partitions of `Fin n` into `k` blocks of `∏ B, c #B`.
* `TauCeti.egf_blockProductSum`: the exponential formula
  `egf (blockProductSum c) = exp (egf c)` for `c 0 = 0`.

## References

* Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press,
  2009, Theorem II.1, pp. 100–104.
* Herbert S. Wilf, *generatingfunctionology*, second edition, Academic Press, 1994,
  Theorem 3.4.1, p. 81.
-/

public section

namespace TauCeti

open Finset PowerSeries
open scoped Nat

variable {R : Type*}

section Semiring

variable [Semiring R] [Algebra ℚ R]

/-- The exponential generating function `∑ aₙ Xⁿ / n!` of a sequence `a` with values in a
`ℚ`-algebra. -/
noncomputable def egf (a : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n => algebraMap ℚ R (1 / n !) * a n

@[simp]
theorem coeff_egf (a : ℕ → R) (n : ℕ) : coeff n (egf a) = algebraMap ℚ R (1 / n !) * a n := by
  simp [egf]

@[simp]
theorem constantCoeff_egf (a : ℕ → R) : constantCoeff (egf a) = a 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

/-- The sequence is recovered from its exponential generating function: `n! [Xⁿ] egf a = aₙ`. -/
theorem factorial_mul_coeff_egf (a : ℕ → R) (n : ℕ) : (n ! : R) * coeff n (egf a) = a n := by
  rw [coeff_egf, ← mul_assoc, Nat.natCast_factorial_mul_algebraMap_one_div, one_mul]

/-- A sequence is determined by its exponential generating function. -/
theorem egf_injective : Function.Injective (egf : (ℕ → R) → R⟦X⟧) := fun a b h =>
  funext fun n => by rw [← factorial_mul_coeff_egf a n, h, factorial_mul_coeff_egf]

@[simp]
theorem egf_inj {a b : ℕ → R} : egf a = egf b ↔ a = b :=
  egf_injective.eq_iff

@[simp]
theorem egf_zero : egf (0 : ℕ → R) = 0 := by
  ext n
  simp

@[simp]
theorem egf_add (a b : ℕ → R) : egf (a + b) = egf a + egf b := by
  ext n
  simp [mul_add]

@[simp]
theorem egf_smul {S : Type*} [Semiring S] [Module S R] [SMulCommClass S R R] (s : S)
    (a : ℕ → R) : egf (s • a) = s • egf a := by
  ext n
  simp [mul_smul_comm]

/-- A ring homomorphism between `ℚ`-algebras maps the exponential generating function of a
sequence to that of the image sequence. -/
@[simp]
theorem _root_.RingHom.map_egf {S : Type*} [Semiring S] [Algebra ℚ S] (f : R →+* S) (a : ℕ → R) :
    map f (egf a) = egf fun n => f (a n) := by
  ext n
  rw [coeff_map, coeff_egf, coeff_egf, map_mul, RingHom.map_rat_algebraMap]

/-- **Products of exponential generating functions.** The product `egf a * egf b` is the
exponential generating function of the binomial convolution `hurwitzMul a b` of `a` and `b`. -/
theorem egf_mul_egf (a b : ℕ → R) : egf a * egf b = egf (hurwitzMul a b) := by
  ext n
  rw [coeff_mul, coeff_egf, hurwitzMul_eq_sum_antidiagonal, mul_sum]
  refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
  obtain rfl : i + j = n := mem_antidiagonal.1 hij
  have hC : ((i + j).choose j : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left j i)).ne'
  have h : (1 / (i + j)! : ℚ) * ((i + j).choose i : ℕ) = 1 / i ! * (1 / j !) := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial i j, Nat.choose_symm_add]
    push_cast
    field_simp
  have h' : algebraMap ℚ R (1 / (i + j)!) * ((i + j).choose i : R) =
      algebraMap ℚ R (1 / i !) * algebraMap ℚ R (1 / j !) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, h, map_mul]
  dsimp only
  -- `algebraMap ℚ R` is central, so the scalars move to the front.
  have hcomm : algebraMap ℚ R (1 / i !) * a i * (algebraMap ℚ R (1 / j !) * b j) =
      algebraMap ℚ R (1 / i !) * algebraMap ℚ R (1 / j !) * (a i * b j) := by
    rw [mul_assoc, Algebra.left_comm, ← mul_assoc]
  rw [nsmul_eq_mul, coeff_egf, coeff_egf, hcomm, ← h', mul_assoc]

end Semiring

section Ring

variable [Ring R] [Algebra ℚ R]

/-- The exponential generating function of the constant sequence `1` is `PowerSeries.exp`. -/
@[simp]
theorem egf_one : egf (1 : ℕ → R) = exp R := by
  ext n
  simp

/-- **Binomial inversion, exponential form.** `egf b = egf a * exp R`, that is `B(x) = A(x) eˣ`,
if and only if `b n = ∑ₖ (n choose k) a k` for all `n`. -/
theorem egf_eq_egf_mul_exp_iff (a b : ℕ → R) :
    egf b = egf a * exp R ↔ ∀ n, b n = ∑ k ∈ range (n + 1), n.choose k • a k := by
  rw [← egf_one, egf_mul_egf, egf_inj, funext_iff]
  simp [hurwitzMul_def]

/-- The cosine series is the exponential generating function of `1, 0, -1, 0, 1, 0, …`. -/
theorem cos_eq_egf : cos R = egf fun n => if Even n then ((-1) ^ (n / 2) : R) else 0 := by
  ext n
  by_cases hn : Even n <;> simp [hn, div_eq_mul_inv, mul_comm]

end Ring

/-- The series `exp X + exp (-X)`, twice the hyperbolic cosine, is the exponential generating
function of `2, 0, 2, 0, …`. -/
theorem exp_add_rescale_neg_one_exp_eq_egf [CommRing R] [Algebra ℚ R] :
    exp R + rescale (-1) (exp R) = egf fun n => if Even n then (2 : R) else 0 := by
  ext n
  rcases Nat.even_or_odd n with hn | hn
  · simp [coeff_rescale, hn.neg_one_pow, hn, ← two_mul, mul_comm]
  · simp [coeff_rescale, hn.neg_one_pow, ← Nat.not_odd_iff_even, hn]

section CommSemiring

variable [CommSemiring R] [Algebra ℚ R]

/-- Differentiating an exponential generating function shifts the sequence. -/
@[simp]
theorem derivative_egf (a : ℕ → R) : d⁄dX (egf a) = egf fun n => a (n + 1) := by
  ext n
  rw [coeff_derivative, coeff_egf, coeff_egf, mul_right_comm,
    ← Nat.algebraMap_one_div_factorial_eq_mul]

/-- **Labelled products of exponential generating functions.** For a finite family `c` of
sequences, `n!` times the coefficient of `Xⁿ` in `∏ᵢ egf (cᵢ)` is the sum over all maps
`f : Fin n → ι` of `∏ᵢ cᵢ (#f⁻¹ {i})`: the maps `f` are the ordered partitions of `Fin n` into
possibly empty blocks indexed by `ι`. -/
theorem factorial_mul_coeff_prod_egf {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℕ → R)
    (n : ℕ) :
    (n ! : R) * coeff n (∏ i, egf (c i)) = ∑ f : Fin n → ι, ∏ i, c i #{j | f j = i} := by
  induction n generalizing c with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, map_prod]
  | succ n ih =>
    -- `c' a` adds one point to the block labelled `a`.
    set c' : ι → ι → ℕ → R := fun a i m => c i (m + if a = i then 1 else 0)
    have hsum : ∑ f : Fin (n + 1) → ι, ∏ i, c i #{j | f j = i} =
        ∑ a, ∑ g : Fin n → ι, ∏ i, c' a i #{j | g j = i} := by
      rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => sum_congr rfl fun g _ => prod_congr rfl fun i _ => ?_
      -- `Fin.cons a g` sends one more point to `a` than `g` does.
      simp only [c']
      congr 1
      rw [card_filter, card_filter, Fin.sum_univ_succ]
      simp [add_comm]
    have hderiv : d⁄dX (∏ i, egf (c i)) = ∑ a, ∏ i, egf (c' a i) := by
      rw [Derivation.leibniz_prod]
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_prod_erase univ _ (mem_univ a), smul_eq_mul, mul_comm]
      congr 1
      · simp [c', derivative_egf]
      · exact prod_congr rfl fun i hi => by simp [c', (ne_of_mem_erase hi).symm]
    rw [hsum, ← sum_congr rfl fun a _ => ih (c' a), ← mul_sum, ← map_sum, ← hderiv,
      coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

/-- **The exponential formula with `k` blocks.** If `c 0 = 0`, then `n!` times the coefficient
of `Xⁿ` in `(egf c)^k` is `k!` times the sum, over the partitions `P` of `Fin n` into exactly `k`
blocks, of `∏ B ∈ P.parts, c #B`. -/
theorem factorial_mul_coeff_egf_pow (c : ℕ → R) (hc : c 0 = 0) (n k : ℕ) :
    (n ! : R) * coeff n (egf c ^ k) =
      k ! * ∑ P : Finpartition (univ : Finset (Fin n)) with #P.parts = k, ∏ B ∈ P.parts, c #B := by
  have h := Finpartition.factorial_mul_sum_prod_parts_eq_sum_prod_fiber (ι := Fin k)
    (fun B : Finset (Fin n) => c #B) (by simpa using hc)
  rw [Fintype.card_fin] at h
  rw [h, ← factorial_mul_coeff_prod_egf, prod_const, card_univ, Fintype.card_fin]

end CommSemiring

/-- The block-product sum of a weight sequence `c`: the sum, over all set partitions `P` of
`Fin n`, of the product over the blocks `B` of `P` of `c #B`. Its value at `n = 0` is `1`, from
the partition of the empty set with no blocks (`TauCeti.blockProductSum_zero`). -/
def blockProductSum [CommSemiring R] (c : ℕ → R) (n : ℕ) : R :=
  ∑ P : Finpartition (univ : Finset (Fin n)), ∏ B ∈ P.parts, c #B

theorem blockProductSum_def [CommSemiring R] (c : ℕ → R) (n : ℕ) :
    blockProductSum c n = ∑ P : Finpartition (univ : Finset (Fin n)), ∏ B ∈ P.parts, c #B :=
  (rfl)

/-- The empty set has exactly one partition, with no blocks. -/
@[simp]
theorem blockProductSum_zero [CommSemiring R] (c : ℕ → R) : blockProductSum c 0 = 1 := by
  -- `Finpartition ⊥` is a `Unique` type whose element is the partition with no blocks.
  rw [blockProductSum, univ_eq_empty, ← bot_eq_empty, Fintype.sum_unique,
    Finpartition.default_eq_empty]
  simp

/-- Avoiding a part of a partition deletes that part: the remaining parts still partition the
complement of the avoided set. -/
private lemma parts_avoid_of_mem_parts {n : ℕ} {P : Finpartition (univ : Finset (Fin n))}
    {B : Finset (Fin n)} (hB : B ∈ P.parts) :
    (P.avoid B).parts = P.parts.erase B := by
  ext C
  rw [Finpartition.mem_avoid, Finset.mem_erase]
  constructor
  · rintro ⟨D, hD, hDB, rfl⟩
    have hne : D ≠ B := fun h => hDB (h ▸ le_rfl)
    have hdisj : Disjoint D B := P.disjoint hD hB hne
    rw [Finset.sdiff_eq_self_iff_disjoint.mpr hdisj]
    exact ⟨hne, hD⟩
  · rintro ⟨hCB, hC⟩
    refine ⟨C, hC, ?_, ?_⟩
    · intro hle
      have hdisj : Disjoint C B := P.disjoint hC hB hCB
      have hCeq : C ∩ B = C := Finset.inter_eq_left.mpr hle
      have hempty : C = ∅ := by
        rw [← hCeq]
        exact Finset.disjoint_iff_inter_eq_empty.mp hdisj
      exact (P.ne_bot hC) (by simpa using hempty)
    · exact Finset.sdiff_eq_self_iff_disjoint.mpr (P.disjoint hC hB hCB)

/-- The block-product sum over the partitions of a finite subset of `Fin n` depends only on the
cardinality of the subset. -/
private lemma sum_finpartition_prod_eq_blockProductSum {n : ℕ} (s : Finset (Fin n))
    [CommSemiring R] (c : ℕ → R) :
    ∑ P : Finpartition s, ∏ B ∈ P.parts, c #B = blockProductSum c #s := by
  obtain ⟨m, f, hf, rfl⟩ :
      ∃ (m : ℕ) (f : Fin m → Fin n), Function.Injective f ∧
        (univ : Finset (Fin m)).image f = s :=
    ⟨#s, (↑) ∘ s.equivFin.symm, Subtype.val_injective.comp s.equivFin.symm.injective, by
      rw [← image_image, image_univ_equiv, univ_eq_attach, attach_image_val]⟩
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin,
    blockProductSum]
  refine (Fintype.sum_bijective (Finpartition.comap f)
    (Finpartition.comap_bijective_of_injOn hf.injOn)
    (fun P : Finpartition ((univ : Finset (Fin m)).image f) => ∏ B ∈ P.parts, c #B)
    (fun P : Finpartition (univ : Finset (Fin m)) => ∏ B ∈ P.parts, c #B)
    (fun P => ?_))
  rw [Finpartition.prod_parts_comap]
  refine Finset.prod_congr rfl fun C hC => ?_
  rw [← Finset.card_image_of_injective _ hf, Finpartition.image_filter_mem_of_mem_parts hC]

/-- A partition of `univ \ B` extends to a partition of `univ` with `B` as a part, and this is
inverse to avoiding `B` on partitions in which `B` is a part. -/
private noncomputable def extendEquiv {n : ℕ} {B : Finset (Fin n)} (hB : B.Nonempty) :
    Finpartition ((univ : Finset (Fin n)) \ B) ≃
      {P : Finpartition (univ : Finset (Fin n)) // B ∈ P.parts} where
  toFun Q :=
    ⟨Q.extend (Finset.ne_empty_iff_nonempty.mpr hB) disjoint_sdiff_self_left
        (Finset.sdiff_union_of_subset (Finset.subset_univ B)), by
      rw [Finpartition.extend_parts]
      exact Finset.mem_insert_self B Q.parts⟩
  invFun P := P.val.avoid B
  left_inv Q := by
    apply Finpartition.ext
    have hBnotMem : B ∉ Q.parts := by
      intro hmem
      obtain ⟨x, hx⟩ := hB
      have hx' : x ∈ (univ : Finset (Fin n)) \ B := Q.le hmem hx
      simp [hx] at hx'
    have hmem : B ∈ (Q.extend (Finset.ne_empty_iff_nonempty.mpr hB) disjoint_sdiff_self_left
        (Finset.sdiff_union_of_subset (Finset.subset_univ B))).parts := by
      rw [Finpartition.extend_parts]
      exact Finset.mem_insert_self B Q.parts
    rw [parts_avoid_of_mem_parts hmem, Finpartition.extend_parts, Finset.erase_insert hBnotMem]
  right_inv P := by
    apply Subtype.ext
    apply Finpartition.ext
    rw [Finpartition.extend_parts, parts_avoid_of_mem_parts P.property,
      Finset.insert_erase P.property]

/-- Summing over partitions in which `B` is a part is the same as summing over partitions of
`univ \ B`, with a factor `c #B` for the part `B`. -/
private lemma sum_finpartition_ite_mem_parts {n : ℕ} [CommSemiring R] (c : ℕ → R)
    (B : Finset (Fin n)) :
    ∑ P : Finpartition (univ : Finset (Fin n)),
        (if B ∈ P.parts then (#B : R) * ∏ C ∈ P.parts, c #C else 0)
      = (#B : R) * c #B *
          ∑ Q : Finpartition ((univ : Finset (Fin n)) \ B), ∏ D ∈ Q.parts, c #D := by
  by_cases hB : B.Nonempty
  · have hsub :
        ∑ P : Finpartition (univ : Finset (Fin n)),
            (if B ∈ P.parts then (#B : R) * ∏ C ∈ P.parts, c #C else 0)
          = ∑ P : {P : Finpartition (univ : Finset (Fin n)) // B ∈ P.parts},
              (#B : R) * ∏ C ∈ P.val.parts, c #C := by
      rw [← Finset.sum_filter]
      rw [Finset.sum_subtype (p := fun P : Finpartition (univ : Finset (Fin n)) => B ∈ P.parts)
        (s := Finset.univ.filter fun P : Finpartition (univ : Finset (Fin n)) => B ∈ P.parts)
        (fun P => by simp) (fun P => (#B : R) * ∏ C ∈ P.parts, c #C)]
    have hnotmem : ∀ Q : Finpartition ((univ : Finset (Fin n)) \ B), B ∉ Q.parts := by
      intro Q hmem
      obtain ⟨x, hx⟩ := hB
      have hx' : x ∈ (univ : Finset (Fin n)) \ B := Q.le hmem hx
      simp [hx] at hx'
    rw [hsub, Finset.mul_sum]
    refine (Fintype.sum_equiv (extendEquiv hB)
      (fun Q => (#B : R) * c #B * ∏ D ∈ Q.parts, c #D)
      (fun P : {P : Finpartition (univ : Finset (Fin n)) // B ∈ P.parts} =>
        (#B : R) * ∏ C ∈ P.val.parts, c #C)
      (fun Q => ?_)).symm
    simp only [extendEquiv, Equiv.coe_fn_mk]
    rw [Finpartition.extend_parts, Finset.prod_insert (hnotmem Q)]
    ring
  · have hBempty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    simp [hBempty]

/-- The size `n` of `Fin n` times the block-product sum is the sum over partitions with a
distinguished block, weighted by the size of that block. -/
private lemma n_mul_blockProductSum_eq_sum_parts [CommSemiring R] (c : ℕ → R) (n : ℕ) :
    (n : R) * blockProductSum c n =
      ∑ P : Finpartition (univ : Finset (Fin n)),
        ∑ B ∈ P.parts, (#B : R) * ∏ C ∈ P.parts, c #C := by
  rw [blockProductSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [← Nat.cast_sum, P.sum_card_parts, Finset.card_univ, Fintype.card_fin]

/-- Regrouping over the distinguished block of a partition gives the sum over subsets `B` of
`Fin n` and partitions of the complement of `B`. -/
private lemma sum_parts_eq_sum_complement [CommSemiring R] (c : ℕ → R) (n : ℕ) :
    ∑ P : Finpartition (univ : Finset (Fin n)),
        ∑ B ∈ P.parts, (#B : R) * ∏ C ∈ P.parts, c #C
      = ∑ B : Finset (Fin n), (#B : R) * c #B * blockProductSum c (n - #B) := by
  calc ∑ P : Finpartition (univ : Finset (Fin n)),
        ∑ B ∈ P.parts, (#B : R) * ∏ C ∈ P.parts, c #C
      = ∑ B : Finset (Fin n), ∑ P : Finpartition (univ : Finset (Fin n)),
          (if B ∈ P.parts then (#B : R) * ∏ C ∈ P.parts, c #C else 0) := by
        calc ∑ P : Finpartition (univ : Finset (Fin n)),
              ∑ B ∈ P.parts, (#B : R) * ∏ C ∈ P.parts, c #C
            = ∑ P : Finpartition (univ : Finset (Fin n)), ∑ B : Finset (Fin n),
                (if B ∈ P.parts then (#B : R) * ∏ C ∈ P.parts, c #C else 0) := by
              refine Finset.sum_congr rfl fun P _ => ?_
              rw [← Finset.sum_filter]
              congr 1
              ext B
              simp
          _ = ∑ B : Finset (Fin n), ∑ P : Finpartition (univ : Finset (Fin n)),
                (if B ∈ P.parts then (#B : R) * ∏ C ∈ P.parts, c #C else 0) := by
              rw [Finset.sum_comm]
    _ = ∑ B : Finset (Fin n), (#B : R) * c #B *
          ∑ Q : Finpartition ((univ : Finset (Fin n)) \ B), ∏ D ∈ Q.parts, c #D := by
        refine Finset.sum_congr rfl fun B _ => sum_finpartition_ite_mem_parts c B
    _ = ∑ B : Finset (Fin n), (#B : R) * c #B * blockProductSum c (n - #B) := by
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [sum_finpartition_prod_eq_blockProductSum,
          Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ,
          Fintype.card_fin]

/-- Grouping subsets of `Fin n` by cardinality rewrites the sum over complements as a sum over
block sizes with binomial multiplicities. -/
private lemma sum_complement_eq_choose_sum [CommSemiring R] (c : ℕ → R) (n : ℕ) :
    ∑ B : Finset (Fin n), (#B : R) * c #B * blockProductSum c (n - #B)
      = ∑ k ∈ range (n + 1), (n.choose k : R) * k * c k * blockProductSum c (n - k) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := fun B : Finset (Fin n) => #B)
    (fun B _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using B.card_le_univ)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfilt : (Finset.univ.filter fun B : Finset (Fin n) => #B = k)
      = Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext B
    simp [Finset.mem_powersetCard]
  rw [hfilt]
  have hconst : ∀ B ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      (#B : R) * c #B * blockProductSum c (n - #B) =
        (k : R) * c k * blockProductSum c (n - k) := by
    intro B hB
    rw [(Finset.mem_powersetCard.mp hB).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The derivative form of the exponential formula** (Wilf, Theorem 3.10.1): for every weight
sequence `c` and every `n`,
`n · h(n) = ∑_{k=0}^{n} (n choose k) · k · c(k) · h(n − k)` with `h` the block-product
sum. -/
theorem mul_blockProductSum [CommSemiring R] (c : ℕ → R) (n : ℕ) :
    (n : R) * blockProductSum c n =
      ∑ k ∈ range (n + 1), (n.choose k : R) * k * c k * blockProductSum c (n - k) := by
  rw [n_mul_blockProductSum_eq_sum_parts, sum_parts_eq_sum_complement,
    sum_complement_eq_choose_sum]

/-- **The exponential formula** (Flajolet–Sedgewick, Theorem II.1; Wilf, Theorem 3.4.1). If
`c 0 = 0`, the exponential generating function of the block-product sum of `c` is the
exponential of the exponential generating function of `c`. -/
theorem egf_blockProductSum [CommRing R] [Algebra ℚ R] (c : ℕ → R) (hc : c 0 = 0) :
    egf (blockProductSum c) = (exp R).subst (egf c) := by
  have hC : constantCoeff (egf c) = 0 := by simp [hc]
  ext n
  -- Only the powers `(egf c)^k` with `k ≤ n` contribute to the coefficient of `Xⁿ`.
  have hsupp : Function.support (fun k => coeff k (exp R) • coeff n (egf c ^ k)) ⊆
      range (n + 1) := fun k hk => by
    rw [coe_range, Set.mem_Iio, Nat.lt_succ_iff]
    by_contra hnk
    refine hk ?_
    simp only [coeff_of_lt_order n ((Nat.cast_lt.2 (not_le.1 hnk)).trans_le
      (le_order_pow_of_constantCoeff_eq_zero k hC)), smul_zero]
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hC), finsum_eq_sum_of_support_subset _ hsupp,
    coeff_egf]
  simp_rw [coeff_exp, smul_eq_mul]
  -- Group the partitions of `Fin n` by their number of blocks, which is at most `n`.
  have key : blockProductSum c n =
      n ! * ∑ k ∈ range (n + 1), algebraMap ℚ R (1 / k !) * coeff n (egf c ^ k) := by
    rw [mul_sum, blockProductSum, ← sum_fiberwise_of_maps_to (g := fun P => #P.parts)
      (t := range (n + 1)) fun P _ => mem_range.2 (Nat.lt_succ_of_le (by
        simpa using P.card_parts_le_card))]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, factorial_mul_coeff_egf_pow c hc, ← mul_assoc,
      Nat.algebraMap_one_div_mul_natCast_factorial, one_mul]
  rw [key, ← mul_assoc, Nat.algebraMap_one_div_mul_natCast_factorial, one_mul]

end TauCeti
