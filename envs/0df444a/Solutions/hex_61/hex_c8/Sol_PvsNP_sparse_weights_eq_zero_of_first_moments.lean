-- Prove2me | solution 1 for PvsNP.sparse_weights_eq_zero_of_first_moments
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T21:14:17.594098+00:00
-- url     : https://prove2.me/submissions/69483be5-7f60-48c5-bb4a-90cd51a0d478

import Mathlib

set_option autoImplicit false

theorem solution {Index F : Type*}
    [Fintype Index] [Field F] [DecidableEq F] (label weight : Index → F)
    (distinct : Function.Injective label) (k : ℕ)
    (sparse : (Finset.univ.filter (fun i => weight i ≠ 0)).card ≤ k)
    (vanishes : ∀ j : ℕ, j < k → (∑ i : Index, weight i * label i ^ j) = 0) :
    weight = 0 := by
  classical
  let support := (Finset.univ : Finset Index).filter (fun i => weight i ≠ 0)
  let e : Fin support.card ≃ {i // i ∈ support} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe support)).symm
  let a (i : Fin support.card) := label (e i).val
  let w (i : Fin support.card) := weight (e i).val
  have aInj : Function.Injective a :=
    distinct.comp (Subtype.val_injective.comp e.injective)
  have moments (j : Fin support.card) :
      (∑ i : Fin support.card, w i * a i ^ (j : ℕ)) = 0 := by
    calc
      _ = ∑ i : {i // i ∈ support}, weight i.val * label i.val ^ (j : ℕ) :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ i ∈ support, weight i * label i ^ (j : ℕ) :=
        support.sum_coe_sort (fun i => weight i * label i ^ (j : ℕ))
      _ = ∑ i : Index, weight i * label i ^ (j : ℕ) := by
        apply Finset.sum_subset (Finset.subset_univ support)
        intro i _ outside
        have hz : weight i = 0 := by simpa [support] using outside
        rw [hz, zero_mul]
      _ = 0 := vanishes _ (j.isLt.trans_le sparse)
  have wz : w = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero aInj moments
  funext i
  by_cases hi : weight i = 0
  · exact hi
  · have mem : i ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    let j := e.symm ⟨i, mem⟩
    have at_j := congrFun wz j
    change weight (e (e.symm ⟨i, mem⟩)).val = 0 at at_j
    simpa using at_j

#print axioms solution
