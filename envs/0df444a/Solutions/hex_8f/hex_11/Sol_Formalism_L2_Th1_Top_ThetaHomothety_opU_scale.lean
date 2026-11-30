-- Prove2me | solution 1 for Formalism.L2.Th1.Top.ThetaHomothety.opU_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:47:55.533235+00:00
-- url     : https://prove2.me/submissions/a90be4fd-40b8-44a0-952f-0d93c1345bff

import Definitions.hex_90.hex_7b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementM
import Definitions.hex_d9.hex_e2.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormTwelveCubedEqOneOfFiveLePrime
import Definitions.hex_62.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_Taylor
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_b7.hex_be.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThetaAdditiveHomogeneousHomothety
import Theorems.hex_fc.hex_70.Thm_Formalism_L2_Th1_Top_ThetaHomothety_herm_scale
import Theorems.hex_39.hex_91.Thm_Formalism_L2_Th1_F_Homog_herm_scale
import Theorems.hex_56.hex_97.Thm_Formalism_L2_Th1_F_Homog_normalizedTheta_scale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy jInv)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.InvariantFactorPaths.G7 (at1)
open Formalism.L2.Th1.Top.ThetaHomothety
open Formalism.L2.Th1.F (scalePair opU herm th0 area taylor0 sgStar)
namespace Formalism.L2.Th1.Top.ThetaHomothety
theorem _root_.solution (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (ω₀ s z : ℂ) :
    opU (scalePair L c hc) (c * s) (th0 (scalePair L c hc) (c * ω₀ / 2)) (c * z) =
      opU L s (th0 L (ω₀ / 2)) z := by
  unfold opU
  rw [herm_scale L c hc z s, herm_scale L c hc s s]
  have h1 : c * ω₀ / 2 = c * (ω₀ / 2) := by ring
  have h2 : c * z + c * s = c * (z + s) := by ring
  rw [h1, h2, Formalism.L2.Th1.F.Homog.normalizedTheta_scale (L := L) (c := c) (hc := hc)]
end Formalism.L2.Th1.Top.ThetaHomothety
