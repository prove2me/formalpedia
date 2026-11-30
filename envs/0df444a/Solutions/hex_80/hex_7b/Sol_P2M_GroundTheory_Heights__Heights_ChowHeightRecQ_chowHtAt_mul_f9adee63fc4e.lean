-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_mul_f9adee63fc4e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:25:36.065966+00:00
-- url     : https://prove2.me/submissions/6a813242-d7e3-4a8b-a167-ee4be3d2945b

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
import Theorems.hex_6e.hex_72.Thm_P2M_GroundTheory_Heights__Heights_finsum_log_gaussNorm_mul_2d474f4b01c5
import Theorems.hex_90.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_mahlerMul_d866b4823dac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.ChowHeightRecQ
theorem _root_.solution (h : HermNorm n) (k δ₁ δ₂ : ℕ) {f₁ f₂ : MvPolynomial (Fin k × Fin n) ℚ}
    (h₁ : f₁ ≠ 0) (h₂ : f₂ ≠ 0) :
    chowHtAt h k (δ₁ + δ₂) (f₁ * f₂) = chowHtAt h k δ₁ f₁ + chowHtAt h k δ₂ f₂ := by
  unfold chowHtAt
  rw [finsum_log_gaussNorm_mul h₁ h₂, map_mul,
    mahlerMul n k h _ _ (fun h0 => h₁ (map_injective _ (Rat.castHom ℂ).injective (by rw [h0, map_zero])))
      (fun h0 => h₂ (map_injective _ (Rat.castHom ℂ).injective (by rw [h0, map_zero])))]
  push_cast
  ring
end GroundTheory.Heights₂.Heights.ChowHeightRecQ
