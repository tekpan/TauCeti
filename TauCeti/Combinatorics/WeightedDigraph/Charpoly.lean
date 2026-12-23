/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Combinatorics.WeightedDigraph.MatrixTree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Combinatorics.WeightedDigraph.Balanced

/-!
# The characteristic polynomial of the out-degree Laplacian

Let `w` be a weight function on the ordered pairs of a finite nonempty vertex type with `n`
elements, `L` its out-degree Laplacian and `τ r` the sum of the weights of the spanning
arborescences converging to `r`. The coefficient of `X` in the characteristic polynomial of `L` is
`(-1) ^ (n - 1)` times the sum of the principal minors of `L` of size `n - 1`, and by the directed
matrix-tree theorem these minors are the numbers `τ r`. When the weights are balanced, all `τ r`
are equal, so `n * τ r` is the product of the eigenvalues of `L` with one copy of `0` removed.

## Main results

* `TauCeti.sum_arborescenceSum_eq_coeff_charpoly`: over a commutative ring,
  `∑ r, τ r = (-1) ^ (n - 1) * L.charpoly.coeff 1`.
* `TauCeti.card_mul_arborescenceSum_eq_coeff_charpoly`: for balanced weights,
  `n * τ r = (-1) ^ (n - 1) * L.charpoly.coeff 1` for every `r`.
* `TauCeti.card_mul_arborescenceSum_eq_prod_roots`: for balanced weights over a domain in
  which the characteristic polynomial of `L` splits, `n * τ r = (L.charpoly.roots.erase 0).prod`.

## References

* R. P. Stanley, *Algebraic Combinatorics: Walks, Trees, Tableaux, and More*, Springer, 2013,
  Lemma 9.9 and Corollary 10.5.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Lemma 5.6.5 and Corollary 5.6.6.
-/

public section

open Finset Matrix Polynomial

namespace TauCeti

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The characteristic polynomial of the out-degree Laplacian.** Over a commutative ring, the sum
of the arborescence sums over all roots is `(-1) ^ (n - 1)` times the coefficient of `X` in the
characteristic polynomial of the out-degree Laplacian, where `n` is the number of vertices. -/
theorem sum_arborescenceSum_eq_coeff_charpoly {R : Type*} [CommRing R] [Nonempty V]
    (w : V → V → R) :
    ∑ r, arborescenceSum w r =
      (-1) ^ (Fintype.card V - 1) * (outLaplacian w).charpoly.coeff 1 := by
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hcoeff := charpoly_coeff_eq_sum_minors (outLaplacian w) (Fintype.card V - 1) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hn] at hcoeff
  rw [hcoeff, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  -- The vertex sets of size `n - 1` are the complements of the single vertices.
  refine sum_nbij (fun r ↦ univ.erase r) (fun r _ ↦ ?_) (fun r _ s _ h ↦ ?_) (fun s hs ↦ ?_)
    fun r _ ↦ ?_
  · rw [mem_powersetCard_univ, card_erase_of_mem (mem_univ r), card_univ]
  · exact (erase_inj univ (mem_univ r)).1 h
  · rw [mem_coe, mem_powersetCard_univ] at hs
    obtain ⟨r, hr⟩ := card_eq_one.1 (show #sᶜ = 1 by rw [card_compl]; omega)
    exact ⟨r, mem_coe.2 (mem_univ r), by
      beta_reduce
      rw [← compl_singleton, ← hr, compl_compl]⟩
  · rw [← det_submatrix_outLaplacian,
      ← det_submatrix_equiv_self (Equiv.subtypeEquivRight fun v ↦ show v ∈ univ.erase r ↔ v ≠ r by
        simp), submatrix_submatrix]
    rfl

/-- For balanced weights, the number `n` of vertices times the arborescence sum at any root is
`(-1) ^ (n - 1)` times the coefficient of `X` in the characteristic polynomial of the out-degree
Laplacian. -/
theorem card_mul_arborescenceSum_eq_coeff_charpoly {R : Type*} [CommRing R] {w : V → V → R}
    (hbal : ∀ v, ∑ u, w v u = ∑ u, w u v) (r : V) :
    (Fintype.card V : R) * arborescenceSum w r =
      (-1) ^ (Fintype.card V - 1) * (outLaplacian w).charpoly.coeff 1 := by
  have : Nonempty V := ⟨r⟩
  rw [← sum_arborescenceSum_eq_coeff_charpoly,
    sum_congr rfl fun s _ ↦ arborescenceSum_eq_of_sum_eq_sum hbal s r, sum_const, card_univ,
    nsmul_eq_mul]

/-- **The eigenvalue form of the directed matrix-tree theorem.** If the weights are balanced,
with values in a domain over which the characteristic polynomial of the out-degree Laplacian splits,
then the number of vertices times the arborescence sum at any root is the product of the eigenvalues
of the out-degree Laplacian with one copy of `0` removed. -/
theorem card_mul_arborescenceSum_eq_prod_roots {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {w : V → V → R} (hbal : ∀ v, ∑ u, w v u = ∑ u, w u v)
    (hsplit : (outLaplacian w).charpoly.Splits) (r : V) :
    (Fintype.card V : R) * arborescenceSum w r =
      ((outLaplacian w).charpoly.roots.erase 0).prod := by
  have : Nonempty V := ⟨r⟩
  have hmonic := charpoly_monic (outLaplacian w)
  have h0 : (0 : R) ∈ (outLaplacian w).charpoly.roots := by
    rw [mem_roots hmonic.ne_zero, IsRoot.def, ← coeff_zero_eq_eval_zero]
    simpa [det_outLaplacian_eq_zero] using det_eq_sign_charpoly_coeff (outLaplacian w)
  have hcard : ((outLaplacian w).charpoly.roots.erase 0).card = Fintype.card V - 1 := by
    rw [Multiset.card_erase_of_mem h0, ← hsplit.natDegree_eq_card_roots, charpoly_natDegree_eq_dim,
      Nat.pred_eq_sub_one]
  -- Split off one factor `X` from the characteristic polynomial.
  have hprod : (outLaplacian w).charpoly =
      X * (((outLaplacian w).charpoly.roots.erase 0).map fun a ↦ X - C a).prod := by
    conv_lhs => rw [hsplit.eq_prod_roots_of_monic hmonic, ← Multiset.cons_erase h0]
    rw [Multiset.map_cons, Multiset.prod_cons, C_0, sub_zero]
  have hcoeff : (outLaplacian w).charpoly.coeff 1 =
      (-1) ^ (Fintype.card V - 1) * ((outLaplacian w).charpoly.roots.erase 0).prod := by
    conv_lhs => rw [hprod, coeff_X_mul, coeff_zero_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
    rw [Multiset.prod_map_neg, hcard]
  rw [card_mul_arborescenceSum_eq_coeff_charpoly hbal, hcoeff, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end TauCeti
