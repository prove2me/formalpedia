-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.h_pair_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:30.575134+00:00
-- url     : https://prove2.me/submissions/cf0b049e-ef62-4d72-8ae1-4ed9243b6c0f

import Theorems.hex_d0.hex_d8.Thm_ChenCapacityTerminals_Exact_Trace_missed_optimum_example

set_option autoImplicit false

open ChenCapacityTerminals.Exact.Trace

/-- Entering capacity as a sum over all vertices with membership indicators. -/
theorem traceH_enter_univ {P : ℕ} (X : Finset (TV P)) :
    enter X = ∑ v : TV P, if v ∈ X then ∑ u : TV P, (if u ∈ X then 0 else cap u v) else 0 := by
  unfold enter
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext u; simp

theorem traceH_inner_a {P : ℕ} (X : Finset (TV P)) (i : Fin P) (hr : (.inl false : TV P) ∉ X) :
    17 + (if (.inr (i, false) : TV P) ∈ X then 0 else 101) ≤
      ∑ u : TV P, (if u ∈ X then 0 else cap u (.inr (i, true))) := by
  have hsub : ({.inl false, .inr (i, false)} : Finset (TV P)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun u => if u ∈ X then 0 else cap u (.inr (i, true))) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (by simp)] at this
  simp only [hr, if_false, cap_r_a, cap_pair] at this
  by_cases hb : (.inr (i, false) : TV P) ∈ X <;> simp [hb] at this ⊢ <;> omega

theorem traceH_inner_b {P : ℕ} (X : Finset (TV P)) (i : Fin P) :
    (if (.inr (i, true) : TV P) ∈ X then 0 else 101) ≤
      ∑ u : TV P, (if u ∈ X then 0 else cap u (.inr (i, false))) := by
  by_cases ha : (.inr (i, true) : TV P) ∈ X
  · simp [ha]
  · have := Finset.single_le_sum
      (f := fun u => if u ∈ X then 0 else cap u (.inr (i, false))) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (.inr (i, true) : TV P))
    simp only [ha, if_false, cap_pair] at this
    simpa [ha] using this

theorem traceH_inner_h {P : ℕ} (X : Finset (TV P)) (hr : (.inl false : TV P) ∉ X) :
    ∑ u : TV P, (if u ∈ X then 0 else cap u (.inl true)) =
      87 + ∑ i : Fin P, ((if (.inr (i, true) : TV P) ∈ X then 0 else 1) +
        (if (.inr (i, false) : TV P) ∈ X then 0 else 1)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type]
  simp only [hr, if_false, cap_r_h, cap_h_out, cap_pair_h, Fintype.sum_bool]
  split_ifs <;> simp

theorem solution (P : ℕ) :
    -- every rooted sink side containing h pays at least 87 + 2P ...
    (∀ X : Finset (TV P), .inl false ∉ X → .inl true ∈ X → 87 + 2 * P ≤ enter X) ∧
    -- ... and {h} attains it, so the pair value of h is 87 + 2P (343 for P = 128)
    enter ({.inl true} : Finset (TV P)) = 87 + 2 * P := by
  refine ⟨fun X hr hh => ?_, (missed_optimum_example P).2.2.2.1⟩
  rw [traceH_enter_univ, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type]
  simp only [hr, hh, if_true, if_false, Fintype.sum_bool]
  rw [traceH_inner_h X hr]
  -- per pair: missing units at h plus the pair's own entering weight is at least 2
  have hpair : ∀ i : Fin P, 2 ≤ ((if (.inr (i, true) : TV P) ∈ X then 0 else 1) +
        (if (.inr (i, false) : TV P) ∈ X then 0 else 1)) +
      ((if (.inr (i, true) : TV P) ∈ X then
          ∑ u : TV P, (if u ∈ X then 0 else cap u (.inr (i, true))) else 0) +
        (if (.inr (i, false) : TV P) ∈ X then
          ∑ u : TV P, (if u ∈ X then 0 else cap u (.inr (i, false))) else 0)) := by
    intro i
    have ha := traceH_inner_a X i hr
    have hb := traceH_inner_b X i
    by_cases h1 : (.inr (i, true) : TV P) ∈ X <;> by_cases h2 : (.inr (i, false) : TV P) ∈ X <;>
      simp only [h1, h2, if_true, if_false] at ha hb ⊢ <;> omega
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpair i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_add_distrib] at hsum
  omega
