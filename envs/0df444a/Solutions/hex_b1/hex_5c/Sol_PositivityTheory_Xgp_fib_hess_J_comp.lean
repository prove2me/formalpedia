-- Prove2me | solution 1 for PositivityTheory.Xgp.fib_hess.J.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:33:25.811882+00:00
-- url     : https://prove2.me/submissions/49694956-2e48-43a7-9c1e-397d861cbc3b

import Mathlib
import Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_SecondDerivativeOfEventuallyEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fib_hess
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace PositivityTheory.Xgp.fib_hess
namespace J
theorem _root_.solution {f : F → ℝ} (T : E →L[ℝ] F) {z : E} {v : ℝ} {L : F → ℝ} {B : F → F → ℝ}
    (hf : J f (T z) v L B) :
    J (fun y => f (T y)) z v (fun u => L (T u)) (fun u w => B (T u) (T w)) := by
  have hc : ContDiffAt ℝ 2 (fun y => f (T y)) z := hf.cd.comp z T.contDiff.contDiffAt
  refine ⟨hc, hf.val, fun u => ?_, fun u w => ?_⟩
  · have : HasFDerivAt (fun y => f (T y)) _ z := (hasFDerivAt_of_contDiffAt_two hf.cd).comp z T.hasFDerivAt
    rw [this.fderiv]; simp [hf.d1]
  · have he : (fun y => fderiv ℝ (fun y => f (T y)) y w) =ᶠ[𝓝 z]
        fun y => fderiv ℝ f (T y) (T w) := by
      filter_upwards [T.continuous.continuousAt.eventually (evD hf.cd)] with y h1
      have : HasFDerivAt (fun y => f (T y)) _ y := h1.hasFDerivAt.comp y T.hasFDerivAt
      rw [this.fderiv]; simp
    have hk : HasFDerivAt (fun y => fderiv ℝ f (T y) (T w)) _ z :=
      (hasD hf.cd (T w)).comp z T.hasFDerivAt
    rw [second_derivative_of_eventually_eq hc he hk]
    simp [hf.d2]
end J
end PositivityTheory.Xgp.fib_hess
