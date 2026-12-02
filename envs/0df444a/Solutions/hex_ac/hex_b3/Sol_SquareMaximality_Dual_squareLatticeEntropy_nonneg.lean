-- Prove2me | solution 1 for SquareMaximality.Dual.squareLatticeEntropy_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:28:36.744169+00:00
-- url     : https://prove2.me/submissions/1d45215b-e3a8-49f1-aaef-2bf318d3c5d8

import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Theorems.hex_c5.hex_02.Thm_SquareMaximality_Rectangle_Entropy_kernelIntegral_eq_squareLatticeEntropy
import Theorems.hex_ce.hex_69.Thm_SquareMaximality_Rectangle_Kernel_kernel_nonneg


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
theorem _root_.solution : 0 ≤ squareLatticeEntropy := by
  rw [← Rectangle.Entropy.kernelIntegral_eq_squareLatticeEntropy]
  exact intervalIntegral.integral_nonneg (by norm_num)
    (fun x _hx ↦ Rectangle.Kernel.kernel_nonneg x)
end SquareMaximality.Dual
