-- Prove2me | solution 1 for GlobalTheory.T.interpolated_metric_curvature_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:20:32.422057+00:00
-- url     : https://prove2.me/submissions/7079bb2a-ab8a-428d-ad33-33556fab5d2a

import Mathlib
import Definitions.hex_d0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedMetricCurvatureBound
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_24.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedMetricCurvatureBoundStatement
import Theorems.hex_93.hex_77.Thm_GlobalTheory_InterpCurvBound_interp_curv_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] {Cμ C₀ C₂ C₃ K : ℝ} {U : Set (ι → ℂ)} {H₀ H : (ι → ℂ) → Matrix n n ℂ} {r s : (ι → ℂ) → ℝ} {G : (ι → ℂ) → Matrix ι ι ℂ}, IsPosFrame U H₀ → IsPosFrame U H → (∀ z ∈ U, 1 < r z) → ContDiffOn ℝ ∞ s U → (∀ z ∈ U, (G z).PosSemidef) → PowComparable U r Cμ H₀ H → OneFormBound U H₀ G (fun z ξ => conn H z ξ - conn H₀ z ξ) C₂ → TwoFormBound U H G (curv H) C₃ → TwoFormBound U H₀ G (curv H₀) C₀ → (0 ≤ Cμ → WeightBound K Cμ U r s G) → TwoFormBound U (interp H₀ H s) G (curv (interp H₀ H s)) (2 * (|C₀| + |C₃| + 2 * C₂ ^ 2 + 4 * |K| + 3 * K ^ 2)) := by
  first | exact @GlobalTheory.InterpCurvBound.interp_curv_bound | exact GlobalTheory.InterpCurvBound.interp_curv_bound | (intros; apply GlobalTheory.InterpCurvBound.interp_curv_bound <;> assumption)
end _root_.GlobalTheory.T
