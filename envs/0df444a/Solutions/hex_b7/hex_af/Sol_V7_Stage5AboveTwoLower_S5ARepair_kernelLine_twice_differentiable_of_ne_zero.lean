-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.kernelLine_twice_differentiable_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:31.196556+00:00
-- url     : https://prove2.me/submissions/08140635-0336-4ae2-a7aa-bd5388710555

import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
import Definitions.hex_17.hex_fe.Def_V7_Proofs_Stage5AboveTwoLower_KernelElementary
import Definitions.hex_63.hex_07.Def_O3_Stage2RouteA
import Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
import Theorems.hex_ab.hex_6e.Thm_V7_Stage5AboveTwoLower_S5ARepair_hasDerivAt_kernelLine_of_ne_zero
import Theorems.hex_5e.hex_07.Thm_V7_Stage5AboveTwoLower_S5ARepair_hasDerivAt_kernelLineGradient_of_ne_zero

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
open O3.Stage2RouteA
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (x h : Point d) (t : ℝ)
    (hz : x + t • h ≠ 0) :
    HasDerivAt (kernelLine r theta x h)
        (kernelLineGradient r theta x h t) t ∧
      HasDerivAt (kernelLineGradient r theta x h)
        (kernelLineHessian r theta x h t) t := by
  exact ⟨hasDerivAt_kernelLine_of_ne_zero (by linarith) x h t hz,
    hasDerivAt_kernelLineGradient_of_ne_zero hr x h t hz⟩
end V7.Stage5AboveTwoLower.S5ARepair
