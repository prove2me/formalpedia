-- Prove2me | solution 2 for GlobalTheory.T.lintegral_abs_pow_integers_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:25:09.278495+00:00
-- url     : https://prove2.me/submissions/eab42485-1c2b-4b4a-a60a-4b81a506f60f

import Mathlib
import Definitions.hex_63.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAbsPowIntegersFinite
import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_ee.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAbsPowIntegersFiniteStatement
import Theorems.hex_85.hex_1d.Thm_GlobalTheory_IntShell_lintegral_int_nabs_rpow_lt_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit Classical
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (μ : Measure k) [μ.IsAddHaarMeasure] (s : ℝ), -1 < s →
    ∫⁻ x, (𝒪[k] : Set k).indicator (fun y => ENNReal.ofReal (if h : y = 0 then 0 else nabs k (Units.mk0 y h)) ^ s) x ∂μ < ⊤ := by
  first | exact @GlobalTheory.IntShell.lintegral_int_nabs_rpow_lt_top | exact GlobalTheory.IntShell.lintegral_int_nabs_rpow_lt_top | (intros; apply GlobalTheory.IntShell.lintegral_int_nabs_rpow_lt_top <;> assumption)
end _root_.GlobalTheory.T
