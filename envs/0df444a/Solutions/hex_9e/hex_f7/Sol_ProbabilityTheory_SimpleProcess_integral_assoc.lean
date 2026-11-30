-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.integral_assoc
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:52:30.190257+00:00
-- url     : https://prove2.me/submissions/9d456328-f31a-484b-b6d1-0b8c5900fe87

import Definitions.hex_1f.hex_04.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F005
import Definitions.hex_b1.hex_d5.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F006
import Theorems.hex_75.hex_ef.Thm_Continuous_stoppedProcess
import Theorems.hex_aa.hex_46.Thm_IsCadlag_stoppedProcess
import Theorems.hex_45.hex_ae.Thm_IsRightContinuous_stoppedProcess
import Theorems.hex_32.hex_03.Thm_MeasureTheory_stoppedProcess_of_eq_coe
import Theorems.hex_69.hex_c1.Thm_ProbabilityTheory_SimpleProcess_stoppedProcess_integral
open MeasureTheory Finset Filter ContinuousLinearMap
open scoped ENNReal Topology
open ProbabilityTheory
variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
variable [NormedAddCommGroup E] [mE : MeasurableSpace E]
variable [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
variable {𝓕 : Filtration ι mΩ}
attribute [local measurability]
  measurableSet_predictable_singleton_bot_prod
  measurableSet_predictable_Ioi_prod
  measurableSet_predictable_Ioc_prod
namespace ElementaryPredictableSet
end ElementaryPredictableSet
open ProbabilityTheory.SimpleProcess
section Module
end Module
section ToFun
end ToFun
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {I : Type*} [NormedAddCommGroup I] [NormedSpace ℝ I]
variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable [MeasurableSpace J] [BorelSpace J] [SecondCountableTopology J]
theorem solution {B₁ : E →L[ℝ] H →L[ℝ] I} {B₂ : F →L[ℝ] G →L[ℝ] H} {B₃ : E →L[ℝ] F →L[ℝ] J}
    {B₄ : J →L[ℝ] G →L[ℝ] I} (hB : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z)
    (V : SimpleProcess E 𝓕) (W : SimpleProcess F 𝓕) (X : ι → Ω → G) :
    integral B₁ V (integral B₂ W X) = integral B₄ (map₂ B₃ V W) X := by
  ext i ω
  let Xi := stoppedProcess X (fun _ ↦ i)
  calc
    _ = V.value.sum fun p v ↦ W.value.sum fun q w ↦ B₄ (B₃ (v ω) (w ω))
        ((Xi (p.2 ⊓ q.2) ω - Xi (p.2 ⊓ q.1) ω) - (Xi (p.1 ⊓ q.2) ω - Xi (p.1 ⊓ q.1) ω)) := by
      simp only [ProbabilityTheory.SimpleProcess.integral, stoppedProcess_integral,
        stoppedProcess_stoppedProcess, map_sub, Finsupp.sum_sub, map_finsuppSum]
      congr! 6 with p v q w <;> simp [Xi, hB, stoppedProcess, min_left_comm, min_assoc,
        -stoppedProcess_of_eq_coe] <;> simp only [← WithTop.coe_min] <;> rfl
    _ = V.value.sum fun p v ↦ W.value.sum fun q w ↦ if q.1 ≤ p.2 ∧ p.1 ≤ q.2 then
        B₄ (B₃ (v ω) (w ω)) (Xi (p.2 ⊓ q.2) ω - Xi (p.1 ⊔ q.1) ω) else 0 := by
      refine Finsupp.sum_congr fun p hp ↦ ?_
      refine Finsupp.sum_congr fun q hq ↦ ?_
      split_ifs with h_le
      · by_cases h_le' : p.1 ≤ q.1
        · simp [h_le, h_le']
        · simp [h_le, (not_le.1 h_le').le]
      · have : p.2 ≤ q.1 ∨ q.2 ≤ p.1 := by contrapose! h_le; exact ⟨h_le.1.le, h_le.2.le⟩
        rcases this with h_le | h_le
        · have h : p.1 ≤ p.2 ∧ p.2 ≤ q.1 ∧ q.1 ≤ q.2 := by
            simp [h_le, V.le_of_mem_support_value p hp, W.le_of_mem_support_value q hq]
          simp [h, h.2.1.trans h.2.2, h.1.trans h.2.1, (h.1.trans h.2.1).trans h.2.2]
        · have h : q.1 ≤ q.2 ∧ q.2 ≤ p.1 ∧ p.1 ≤ p.2 := by
            simp [h_le, W.le_of_mem_support_value q hq, V.le_of_mem_support_value p hp]
          simp [h, h.2.1.trans h.2.2, h.1.trans h.2.1, (h.1.trans h.2.1).trans h.2.2]
    _ = _ := by
      simp [ProbabilityTheory.SimpleProcess.integral, Finsupp.sum_sum_index, Xi, -map_sub, ite_apply, apply_ite (α := J),
        DFunLike.ite_apply]
