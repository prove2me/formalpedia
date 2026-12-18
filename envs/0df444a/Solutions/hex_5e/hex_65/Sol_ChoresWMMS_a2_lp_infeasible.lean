-- Prove2me | solution 1 for ChoresWMMS.a2_lp_infeasible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:51:37.166863+00:00
-- url     : https://prove2.me/submissions/51d67ffe-fe8f-4273-8925-e68bbfbfbc4e

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS.A2

open Finset

/-- The two-agent instance: weights `(1, 3)`, costs `v_1 = (5, 8)`, `v_2 = (13, 5)`. -/
def I0 : Instance (Fin 2) (Fin 2) := ⟨![1, 3], ![![5, 8], ![13, 5]]⟩

theorem sup2 (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro j _
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' f (mem_univ 0)) (Finset.le_sup' f (mem_univ 1))

theorem two_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  rcases k with ⟨k, hk⟩
  interval_cases k <;> simp

theorem cost_bundle (i : Fin 2) (A : Fin 2 → Fin 2) (j : Fin 2) :
    I0.cost i (bundle A j) =
      (if A 0 = j then I0.v i 0 else 0) + (if A 1 = j then I0.v i 1 else 0) := by
  unfold Instance.cost bundle
  rw [Finset.sum_filter, Fin.sum_univ_two]

theorem unf (i : Fin 2) (A : Fin 2 → Fin 2) :
    unfairness I0 i A = max (I0.cost i (bundle A 0) / I0.w 0) (I0.cost i (bundle A 1) / I0.w 1) := by
  unfold unfairness
  exact sup2 _

theorem wmms0 : WMMS I0 0 = 13 / 3 := by
  unfold WMMS
  have hw : I0.w 0 = 1 := rfl
  rw [hw, one_mul]
  apply le_antisymm
  · refine le_trans (Finset.inf'_le _ (mem_univ (fun _ => (1 : Fin 2)))) ?_
    rw [unf, cost_bundle, cost_bundle]
    simp [I0]; norm_num
  · apply Finset.le_inf'
    intro A _
    rw [unf, cost_bundle, cost_bundle]
    rcases two_cases (A 0) with h0 | h0 <;> rcases two_cases (A 1) with h1 | h1 <;>
      simp [h0, h1, I0] <;> norm_num

theorem wmms1 : WMMS I0 1 = 15 := by
  unfold WMMS
  have hw : I0.w 1 = 3 := rfl
  rw [hw]
  apply le_antisymm
  · refine le_trans (mul_le_mul_of_nonneg_left
      (Finset.inf'_le _ (mem_univ (![1, 0] : Fin 2 → Fin 2))) (by norm_num)) ?_
    rw [unf, cost_bundle, cost_bundle]
    simp [I0]; norm_num
  · have : (5 : ℝ) ≤ univ.inf' univ_nonempty (fun A => unfairness I0 1 A) := by
      apply Finset.le_inf'
      intro A _
      rw [unf, cost_bundle, cost_bundle]
      rcases two_cases (A 0) with h0 | h0 <;> rcases two_cases (A 1) with h1 | h1 <;>
        simp [h0, h1, I0] <;> norm_num
    linarith

end ChoresWMMS.A2

open ChoresWMMS ChoresWMMS.A2 Finset in
theorem solution :
    ∃ I : Instance (Fin 2) (Fin 2), I.Valid ∧ (∃ A : Fin 2 → Fin 2, IsApproxWMMS I (15 / 13) A) ∧
      ¬ ∃ x : Fin 2 → Fin 2 → ℝ, (∀ i j, 0 ≤ x i j) ∧
        (∀ j, ∑ i ∈ univ.filter (fun i => I.v i j ≤ WMMS I i), x i j = 1) ∧
        (∀ i, ∑ j ∈ univ.filter (fun j => I.v i j ≤ WMMS I i), I.v i j * x i j ≤
          15 / 13 * WMMS I i) := by
  refine ⟨I0, ⟨?_, ?_⟩, ⟨![0, 1], ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp [I0]
  · intro i e; fin_cases i <;> fin_cases e <;> simp [I0]
  · intro i
    fin_cases i
    · show I0.cost 0 (bundle ![0, 1] 0) ≤ 15 / 13 * WMMS I0 0
      rw [wmms0, cost_bundle]; simp [I0]; norm_num
    · show I0.cost 1 (bundle ![0, 1] 1) ≤ 15 / 13 * WMMS I0 1
      rw [wmms1, cost_bundle]; simp [I0]; norm_num
  · rintro ⟨x, hx0, hx1, hload⟩
    have v00 : I0.v 0 0 = 5 := rfl
    have v01 : I0.v 0 1 = 8 := rfl
    have v10 : I0.v 1 0 = 13 := rfl
    have v11 : I0.v 1 1 = 5 := rfl
    have f0 : univ.filter (fun i : Fin 2 => I0.v i 0 ≤ WMMS I0 i) = {1} := by
      ext i; fin_cases i <;> simp [wmms0, wmms1, v00, v01, v10, v11] <;> norm_num
    have f1 : univ.filter (fun i : Fin 2 => I0.v i 1 ≤ WMMS I0 i) = {1} := by
      ext i; fin_cases i <;> simp [wmms0, wmms1, v00, v01, v10, v11] <;> norm_num
    have g1 : univ.filter (fun j : Fin 2 => I0.v 1 j ≤ WMMS I0 1) = univ := by
      ext j; fin_cases j <;> simp [wmms1, v10, v11] <;> norm_num
    have e0 := hx1 0
    have e1 := hx1 1
    rw [f0, sum_singleton] at e0
    rw [f1, sum_singleton] at e1
    have l1 := hload 1
    rw [g1, Fin.sum_univ_two, e0, e1, wmms1] at l1
    rw [v10, v11] at l1
    norm_num at l1
