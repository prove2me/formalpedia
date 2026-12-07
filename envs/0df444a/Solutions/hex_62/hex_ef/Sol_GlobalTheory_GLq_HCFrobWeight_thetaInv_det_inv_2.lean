-- Prove2me | solution 2 for GlobalTheory.GLq.HCFrobWeight.thetaInv_det_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:33.614487+00:00
-- url     : https://prove2.me/submissions/b8612f64-94e3-49e0-8ce7-b6ce2d7abeea

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocity
import Definitions.hex_3f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEq
import Definitions.hex_18.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrrHarishChandraInductionThetaInvDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.HCFrobWeight
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
theorem solution (θ : (ZMod g)ˣ →* ℂˣ) (y : Gn g 1) :
    ((θ⁻¹ (Matrix.GeneralLinearGroup.det y⁻¹) : ℂˣ) : ℂ) = ((θ (Matrix.GeneralLinearGroup.det y) : ℂˣ) : ℂ) := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
