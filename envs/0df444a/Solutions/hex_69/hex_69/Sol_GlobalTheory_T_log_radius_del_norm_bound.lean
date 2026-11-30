-- Prove2me | solution 1 for GlobalTheory.T.log_radius_del_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:41.89649+00:00
-- url     : https://prove2.me/submissions/367af797-9ff8-4e1e-958b-0ff7ae27e8f9

import Mathlib
import Definitions.hex_8c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogRadiusDelNormBound
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
import Definitions.hex_c2.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogRadiusDelNormBoundStatement
import Theorems.hex_7f.hex_af.Thm_GlobalTheory_InterpCurv_del_log_sq_le_and_levi_log_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (r : (ι → ℂ) → ℝ) (G : Matrix ι ι ℂ) (CP : ℝ) (z : ι → ℂ), ContDiffAt ℝ 2 r z → 0 < r z → G.PosSemidef → FormLe (fun ξ η => gradForm r z ξ η / ((r z : ℂ) ^ 2)) (fun ξ η => CP * formOf G ξ η) → FormAbsLe (ddc (fun x => Real.log (r x)) z) CP (formOf G) → ∀ ξ : ι → ℂ, ‖del (fun x => ((Real.log (r x) : ℝ) : ℂ)) z ξ‖ ^ 2 ≤ 2 * Real.pi * |CP| * gnorm G ξ ^ 2 ∧ |(leviForm (fun x => Real.log (r x)) z ξ ξ).re| ≤ 2 * Real.pi * |CP| * gnorm G ξ ^ 2 := by
  first | exact @GlobalTheory.InterpCurv.del_log_sq_le_and_levi_log_le | exact GlobalTheory.InterpCurv.del_log_sq_le_and_levi_log_le | (intros; apply GlobalTheory.InterpCurv.del_log_sq_le_and_levi_log_le <;> assumption)
end _root_.GlobalTheory.T
