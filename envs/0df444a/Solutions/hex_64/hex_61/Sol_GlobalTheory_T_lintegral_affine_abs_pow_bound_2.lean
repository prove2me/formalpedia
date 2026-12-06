-- Prove2me | solution 2 for GlobalTheory.T.lintegral_affine_abs_pow_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:25:09.982529+00:00
-- url     : https://prove2.me/submissions/11874a01-ee40-49b1-8241-0776b315380e

import Mathlib
import Definitions.hex_c0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAffineAbsPowBound
import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_55.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAffineAbsPowBoundStatement
import Theorems.hex_61.hex_c4.Thm_GlobalTheory_KSplit_lintegral_absPow_affine_le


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (μ : Measure k) [μ.IsAddHaarMeasure] (s : ℝ), s < 0 → ∀ a b : k,
    ∫⁻ x, (𝒪[k] : Set k).indicator (fun y => ENNReal.ofReal (if h : a * y + b = 0 then 0 else nabs k (Units.mk0 (a * y + b) h)) ^ s) x ∂μ ≤
      ENNReal.ofReal (if h : a = 0 then 0 else nabs k (Units.mk0 a h)) ^ s *
        (∫⁻ x, (𝒪[k] : Set k).indicator (fun y => ENNReal.ofReal (if h : y = 0 then 0 else nabs k (Units.mk0 y h)) ^ s) x ∂μ + μ (𝒪[k] : Set k)) := by
  first | exact @GlobalTheory.KSplit.lintegral_absPow_affine_le | exact GlobalTheory.KSplit.lintegral_absPow_affine_le | (intros; apply GlobalTheory.KSplit.lintegral_absPow_affine_le <;> assumption)
end _root_.GlobalTheory.T
