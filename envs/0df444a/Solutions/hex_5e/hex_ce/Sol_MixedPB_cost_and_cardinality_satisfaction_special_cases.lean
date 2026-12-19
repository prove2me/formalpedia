-- Prove2me | solution 1 for MixedPB.cost_and_cardinality_satisfaction_special_cases
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:15:03.647362+00:00
-- url     : https://prove2.me/submissions/b3d84a9a-13d1-408b-a261-6be7a1ca07e4

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P) :
    PositiveSatisfaction I I.cost ∧
    (∀ p, projectValue I I.cost p = (supporters I p).card) ∧
    (∀ i S, voterSatisfaction I I.cost i S = costSatisfaction I i S) ∧
    (∀ S, ∑ i, voterSatisfaction I I.cost i S = welfare I S) ∧
    PositiveSatisfaction I (fun _ => 1) ∧
    (∀ p, projectValue I (fun _ => 1) p = (supporters I p).card / I.cost p) ∧
    (∀ i S, voterSatisfaction I (fun _ => 1) i S = ((S ∩ I.approvals i).card : ℝ)) := by
  classical
  have hsat : ∀ (μ : P → ℝ) i (S : Finset P),
      voterSatisfaction I μ i S = ∑ p ∈ S ∩ I.approvals i, μ p := by
    intro μ i S
    unfold voterSatisfaction
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  refine ⟨I.cost_pos, fun p => ?_, fun i S => ?_, fun S => ?_, fun _ => one_pos,
    fun p => ?_, fun i S => ?_⟩
  · have := (I.cost_pos p).ne'
    unfold projectValue; field_simp
  · rw [hsat]; rfl
  · unfold welfare
    exact Finset.sum_congr rfl fun i _ => by rw [hsat]; rfl
  · unfold projectValue; ring
  · rw [hsat, Finset.sum_const, nsmul_eq_mul, mul_one]
