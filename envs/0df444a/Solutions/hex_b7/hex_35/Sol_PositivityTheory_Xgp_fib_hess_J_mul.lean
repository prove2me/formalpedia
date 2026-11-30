-- Prove2me | solution 1 for PositivityTheory.Xgp.fib_hess.J.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:32:40.373453+00:00
-- url     : https://prove2.me/submissions/e2e1d3af-a7f3-4d23-837a-913897affd73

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
theorem _root_.solution {f g : E → ℝ} {z : E} {v v' : ℝ} {L L' : E → ℝ} {B B' : E → E → ℝ}
    (hf : J f z v L B) (hg : J g z v' L' B') :
    J (fun y => f y * g y) z (v * v') (fun u => v * L' u + v' * L u)
      (fun u w => v * B' u w + v' * B u w + L u * L' w + L w * L' u) := by
  have hc : ContDiffAt ℝ 2 (fun y => f y * g y) z := hf.cd.mul hg.cd
  refine ⟨hc, by rw [hf.val, hg.val], fun u => ?_, fun u w => ?_⟩
  · have := ((hasFDerivAt_of_contDiffAt_two hf.cd).fun_mul (hasFDerivAt_of_contDiffAt_two hg.cd)).fderiv
    rw [this]; simp [hf.d1, hg.d1, hf.val, hg.val]
  · have he : (fun y => fderiv ℝ (fun y => f y * g y) y w) =ᶠ[𝓝 z]
        fun y => f y * fderiv ℝ g y w + g y * fderiv ℝ f y w := by
      filter_upwards [evD hf.cd, evD hg.cd] with y h1 h2
      rw [(h1.hasFDerivAt.fun_mul h2.hasFDerivAt).fderiv]; simp
    rw [second_derivative_of_eventually_eq hc he (((hasFDerivAt_of_contDiffAt_two hf.cd).fun_mul (hasD hg.cd w)).fun_add
      ((hasFDerivAt_of_contDiffAt_two hg.cd).fun_mul (hasD hf.cd w)))]
    simp [hf.d1, hg.d1, hf.d2, hg.d2, hf.val, hg.val]
    ring
end J
end PositivityTheory.Xgp.fib_hess
