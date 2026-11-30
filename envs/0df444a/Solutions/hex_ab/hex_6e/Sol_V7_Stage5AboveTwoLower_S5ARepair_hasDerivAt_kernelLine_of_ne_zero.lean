-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.hasDerivAt_kernelLine_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:39:09.428783+00:00
-- url     : https://prove2.me/submissions/203e52c2-1a15-4133-ad0c-4904091d6cc0

import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
import Definitions.hex_17.hex_fe.Def_V7_Proofs_Stage5AboveTwoLower_KernelElementary
import Definitions.hex_63.hex_07.Def_O3_Stage2RouteA
import Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
import Theorems.hex_ed.hex_97.Thm_O3_Stage2RouteA_hasDerivAt_linePower
import Theorems.hex_33.hex_c5.Thm_O3_lpPower_pos_of_ne_zero


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
open O3.Stage2RouteA
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution {r theta : ℝ}
    (hr : 1 < r) (x h : Point d) (t : ℝ)
    (hz : x + t • h ≠ 0) :
    HasDerivAt (kernelLine r theta x h)
      (kernelLineGradient r theta x h t) t := by
  have hr0 : r ≠ 0 := by linarith
  have hS : linePower r x h t ≠ 0 :=
    (O3.lpPower_pos_of_ne_zero hz).ne'
  have hp := (hasDerivAt_linePower hr x h t).rpow_const
    (Or.inl hS) (p := 2 * theta / r)
  have hscaled := hp.const_mul 2
  have halg :
      2 * (linePowerDerivative r x h t * (2 * theta / r) *
        linePower r x h t ^ (2 * theta / r - 1)) =
        kernelLineGradient r theta x h t := by
    rw [kernelLineGradient, linePowerDerivative, linePowerPair]
    field_simp
    ring
  rw [← halg]
  change HasDerivAt
    (fun s : ℝ ↦ 2 * (linePower r x h s) ^ (2 * theta / r)) _ t
  exact hscaled
end V7.Stage5AboveTwoLower.S5ARepair
