-- Prove2me | solution 1 for ChoresWMMS.ELB.gamma_family_tends_to_e
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:17:46.447539+00:00
-- url     : https://prove2.me/submissions/f3685232-5749-4564-b248-da95722e5ccf

import Theorems.hex_45.hex_34.Thm_ChoresWMMS_ELB_theorem_5_2
import Theorems.hex_da.hex_a5.Thm_ChoresWMMS_ELB_endpoints_converge

open Filter Topology ChoresWMMS ChoresWMMS.ELB

theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ [NeZero (t ^ 2)],
      |sInf {β : ℝ | ∃ A : Node (t ^ 2) → Node (t ^ 2), IsApproxWMMS (inst t (t ^ 2)) β A}
        - Real.exp 1| < ε := by
  obtain ⟨hlo, hhi⟩ := endpoints_converge
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hlo ε hε
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hhi ε hε
  refine ⟨max (max N1 N2) 4, fun t ht _ => ?_⟩
  have h4 : 4 ≤ t := le_trans (le_max_right _ _) ht
  have h1 : N1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have h2 : N2 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have hK : t + 1 ≤ t ^ 2 := by nlinarith
  have hb := theorem_5_2 t h4 (t ^ 2) hK
  have hl := hb.2.2.2.2.1
  have hu := hb.2.2.2.2.2
  rw [mul_div_assoc] at hl
  have d1 := hN1 t h1
  have d2 := hN2 t h2
  rw [Real.dist_eq, abs_sub_lt_iff] at d1 d2
  rw [abs_sub_lt_iff]
  constructor <;> linarith
