-- Prove2me | solution 1 for GlobalTheory.ThetaWeberRoad.oddTheta_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T05:41:48.326354+00:00
-- url     : https://prove2.me/submissions/53d942a9-6eff-49e3-b56b-64c90cca401e

import Mathlib
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ThetaConstantWeber
import Definitions.hex_0c.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_ThetaLine
import Definitions.hex_fc.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableOddTheta
import Definitions.hex_8d.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HalfPeriodDiffThetaFourthOfSigmaStarAddition
import Theorems.hex_cd.hex_11.Thm_GlobalTheory_ThetaWeberRoad_neg_cexp
import Theorems.hex_a7.hex_ac.Thm_GlobalTheory_ThetaWeberRoad_thetaConst_one_zero
import Theorems.hex_6a.hex_35.Thm_GlobalTheory_ThetaWeberRoad_oddTheta_eq_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.ThetaWeberRoad
namespace GlobalTheory.ThetaWeberRoad
theorem _root_.solution (τ : UpperHalfPlane) :
    oddTheta τ (1 / 2) = -GlobalTheory.IndefiniteRowSideFullHecke.ThetaConstantWeber.thetaConst 1 0 τ := by
  have h : jacobiTheta₂ (1 / 2 + ((τ : ℂ) + 1) / 2) τ = cexp 0 * jacobiTheta₂ ((τ : ℂ) / 2) τ := by
    rw [show (1 : ℂ) / 2 + ((τ : ℂ) + 1) / 2 = (τ : ℂ) / 2 + 1 by ring, jacobiTheta₂_add_left,
      Complex.exp_zero, one_mul]
  rw [oddTheta_eq_of τ _ _ _ h, thetaConst_one_zero, ← neg_mul, neg_cexp]
  congr 2
  ring
end GlobalTheory.ThetaWeberRoad
