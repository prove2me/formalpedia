-- Prove2me | solution 1 for GlobalTheory.T.parameter_integral_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:43:03.874603+00:00
-- url     : https://prove2.me/submissions/6180e5fc-f8e6-42fc-9a14-884dfdd50865

import Mathlib
import Definitions.hex_7e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterIntegralSmooth
import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_e0.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterIntegralSmoothStatement
import Theorems.hex_fc.hex_13.Thm_GlobalTheory_contDiffOn_integral_mul_kernel_of_compact
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory GlobalTheory.ChernReg
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d : ℕ) (U' C : Set (Fin d → ℂ)) (K : (Fin d → ℂ) × (Fin d → ℂ) → ℝ) (ψ : (Fin d → ℂ) → ℝ), IsOpen U' → IsCompact C → (∀ z ∈ U', ∀ w, w ∉ C → K (z, w) = 0) → MeasureTheory.IntegrableOn ψ C MeasureTheory.volume → ContDiffOn ℝ ∞ K (U' ×ˢ Set.univ) → ContDiffOn ℝ ∞ (fun z => ∫ w, ψ w * K (z, w)) U' := by
  first | exact @GlobalTheory.contDiffOn_integral_mul_kernel_of_compact | exact GlobalTheory.contDiffOn_integral_mul_kernel_of_compact | (intros; apply GlobalTheory.contDiffOn_integral_mul_kernel_of_compact <;> assumption)
end _root_.GlobalTheory.T
