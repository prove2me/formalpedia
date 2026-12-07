-- Prove2me | solution 1 for PositivityTheory.ThKEst.FourInj.nondeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:16.946188+00:00
-- url     : https://prove2.me/submissions/89083093-d4e0-49e2-ba1f-a808bb7a746d

import Mathlib
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_0f.hex_cc.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FourierInjA
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_d6.hex_21.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FourierInj
import Theorems.hex_06.hex_1f.Thm_PositivityTheory_ThKEst_FourInj_exists_ne_one
import Theorems.hex_a1.hex_d7.Thm_Formalism_FrobeniusOrbits_SplitK_exists_ne_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_39.hex_11.Thm_GlobalTheory_CompanionTheory_AdeleAnn_unitary_and_annihilator_eq
import Theorems.hex_0e.hex_cd.Thm_GlobalTheory_SplitWeil_HasConductor_exists_ne_one
import Theorems.hex_7b.hex_45.Thm_UpperTheory_Reformulated_B_UnitaryAnnihilator_unitary_and_annihilator_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels BoundedContinuousFunction
open PositivityTheory.ThKEst.FourInj
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKEst.FourInj
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (x : AF F) (h : ∀ y, ψ (x * y) = 1) : x = 0 := by
  obtain ⟨s, hs⟩ := exists_ne_one hψ
  have hne : ψ ≠ 1 := fun h1 => hs (by rw [h1]; rfl)
  obtain ⟨b, rfl⟩ := (GlobalTheory.CompanionTheory.AdeleAnn.unitary_and_annihilator_eq F ψ hψ.1 hne hψ.2.1).2 x fun a => h _
  by_cases hb : b = 0
  · rw [hb, map_zero]
  · refine absurd ?_ hs
    rw [← h (algebraMap F (AF F) b⁻¹ * s), ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul]
end PositivityTheory.ThKEst.FourInj
