-- Prove2me | solution 2 for GlobalTheory.T.leviForm_weightMetric_orthonormal_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:37:07.730887+00:00
-- url     : https://prove2.me/submissions/b12226bb-43a5-4e29-ab4c-865bbccbec96

import Mathlib
import Definitions.hex_8b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LeviFormWeightMetricOrthonormalDiagonal
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_b1.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LeviFormWeightMetricOrthonormalDiagonalStatement
import Theorems.hex_82.hex_6c.Thm_GlobalTheory_LeviZero_levi_phla_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem _root_.solution : (∀ (r : ℕ) (X : Data E r) (la : Wt X.Ψ r) (x : Frame X.Ψ r), IsOrth X x → ∀ ξ : Fin (nd X) → ℂ, leviM X (phla X la) x 0 ξ = ∑ e : Ent X, sgn X.p0 e.2.1.1 * sgn X.p0 e.2.1.2 * ((la e.1 e.2.1.2 : ℝ) - (la e.1 e.2.1.1 : ℝ)) * ‖ξ (Fintype.equivFin (Ent X) e)‖ ^ 2) := by
  first
  | exact (fun r X la x => (fun hh1 => (fun ξ => (GlobalTheory.LeviZero.levi_phla_zero _ X la x hh1 ξ))))
  | (intros; exact (fun r X la x => (fun hh1 => (fun ξ => (GlobalTheory.LeviZero.levi_phla_zero _ X la x hh1 ξ)))))
  | (apply GlobalTheory.LeviZero.levi_phla_zero <;> first | assumption | infer_instance)
