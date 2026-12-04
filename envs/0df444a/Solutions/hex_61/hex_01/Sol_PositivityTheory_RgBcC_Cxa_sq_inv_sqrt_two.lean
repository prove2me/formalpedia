-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxa.sq_inv_sqrt_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:33:24.118241+00:00
-- url     : https://prove2.me/submissions/9973d944-39b2-415c-b383-0e799f7112f1

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
namespace PositivityTheory.RgBcC.Cxa
end PositivityTheory.RgBcC.Cxa
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxa
open PositivityTheory.RgTw (Mat hb)
variable {n : ℕ}
namespace PositivityTheory.RgBcC.Cxa
theorem _root_.solution : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num
end PositivityTheory.RgBcC.Cxa
