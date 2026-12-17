-- Prove2me | solution 1 for GlobalTheory.T.transgressionTopCoeff_comp_holomorphic_jacobian_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:09:28.861723+00:00
-- url     : https://prove2.me/submissions/b232005b-f8ba-4ce3-a418-deceef444a5f

import Mathlib
import Definitions.hex_a1.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionTopCoeffCompHolomorphicJacobianSq
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_da.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionTopCoeffCompHolomorphicJacobianSqStatement
import Theorems.hex_3a.hex_4d.Thm_GlobalTheory_GoodTop_corrC_comp_holo
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] {ρ : V n → ℝ} {G₀ G₁ : V n → Matrix r r ℂ} {φ : V n → V n} {w : V n}, ContDiffAt ℂ 2 φ w → DifferentiableAt ℝ ρ (φ w) → MContDiffAt 2 G₀ (φ w) → IsUnit (G₀ (φ w)).det → MContDiffAt 2 G₁ (φ w) → IsUnit (G₁ (φ w)).det → corrC (fun x => ρ (φ x)) (fun x => G₀ (φ x)) (fun x => G₁ (φ x)) w = ((‖(fderiv ℂ φ w).det‖ ^ 2 : ℝ) : ℂ) * corrC ρ G₀ G₁ (φ w) := by
  first | exact @GlobalTheory.GoodTop.corrC_comp_holo | exact GlobalTheory.GoodTop.corrC_comp_holo | (intros; apply GlobalTheory.GoodTop.corrC_comp_holo <;> assumption)
end _root_.GlobalTheory.T
