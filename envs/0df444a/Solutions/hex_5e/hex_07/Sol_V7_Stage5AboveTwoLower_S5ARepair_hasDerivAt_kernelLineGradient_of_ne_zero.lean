-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.hasDerivAt_kernelLineGradient_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:39:17.255852+00:00
-- url     : https://prove2.me/submissions/6d476c41-c817-49b4-ad35-786ccf641e16

import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
import Definitions.hex_17.hex_fe.Def_V7_Proofs_Stage5AboveTwoLower_KernelElementary
import Definitions.hex_63.hex_07.Def_O3_Stage2RouteA
import Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
import Theorems.hex_ed.hex_97.Thm_O3_Stage2RouteA_hasDerivAt_linePower
import Theorems.hex_e7.hex_3f.Thm_O3_Stage2RouteA_hasDerivAt_linePowerPair_above_two
import Theorems.hex_33.hex_c5.Thm_O3_lpPower_pos_of_ne_zero


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
open O3.Stage2RouteA
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (x h : Point d) (t : ℝ)
    (hz : x + t • h ≠ 0) :
    HasDerivAt (kernelLineGradient r theta x h)
      (kernelLineHessian r theta x h t) t := by
  have hr0 : r ≠ 0 := by linarith
  have hS : linePower r x h t ≠ 0 :=
    (O3.lpPower_pos_of_ne_zero hz).ne'
  have hpow := (hasDerivAt_linePower (by linarith : 1 < r) x h t).rpow_const
    (Or.inl hS) (p := 2 * theta / r - 1)
  have hpair := hasDerivAt_linePowerPair_above_two hr x h t
  have hprod := hpow.mul hpair
  have halg :
      4 * theta *
        (linePowerDerivative r x h t * (2 * theta / r - 1) *
            linePower r x h t ^ (2 * theta / r - 1 - 1) *
              linePowerPair r x h t +
          linePower r x h t ^ (2 * theta / r - 1) *
            ((r - 1) * weightedSquareSum r x h t)) =
        kernelLineHessian r theta x h t := by
    rw [kernelLineHessian, linePowerDerivative, linePowerPair]
    field_simp
    ring
  have hfun : kernelLineGradient r theta x h =
      fun s : ℝ ↦ (4 * theta) *
        (linePower r x h s ^ (2 * theta / r - 1) * linePowerPair r x h s) := by
    funext s
    rw [kernelLineGradient]
    ring
  rw [hfun]
  rw [← halg]
  exact hprod.const_mul (4 * theta)
end V7.Stage5AboveTwoLower.S5ARepair
