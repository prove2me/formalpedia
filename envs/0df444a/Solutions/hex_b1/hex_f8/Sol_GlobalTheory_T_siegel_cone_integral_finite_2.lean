-- Prove2me | solution 2 for GlobalTheory.T.siegel_cone_integral_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T23:25:15.390741+00:00
-- url     : https://prove2.me/submissions/a0ad89ac-ef2b-42fb-a687-559019064149

import Mathlib
import Definitions.hex_9f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelConeIntegralFinite
import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_75.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelConeIntegralFiniteStatement
import Theorems.hex_79.hex_35.Thm_GlobalTheory_SiegelSet_lintegral_cone_decay_lt_top
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) {c : ℝ}, 0 < c → ∃ L : ℕ,
    ∫⁻ t in GlobalTheory.SiegelSet.cone r c, ENNReal.ofReal ((1 + ∏ i, t i) ^ L)⁻¹ *
      ENNReal.ofReal ((GlobalTheory.SiegelSet.modulus F n t * ∏ i, t i)⁻¹) < ⊤ := by
  first | exact @GlobalTheory.SiegelSet.lintegral_cone_decay_lt_top | exact GlobalTheory.SiegelSet.lintegral_cone_decay_lt_top | (intros; apply GlobalTheory.SiegelSet.lintegral_cone_decay_lt_top <;> assumption)
end _root_.GlobalTheory.T
