-- Prove2me | solution 1 for BN.Xconfig_z0_z_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:03:30.269938+00:00
-- url     : https://prove2.me/submissions/18d7682c-2b0a-44f5-9d2a-c4a56bdaa953

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_bb.hex_70.Thm_BN_Xconfig_z0_z

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
namespace BN
theorem _root_.solution (hs : ∀ i, 0 < s i) (i : Fin k) :
    Xconfig s t ρ x idxZ0 (idxZ i) < 0 := by
  rw [Xconfig_z0_z]
  linarith [Real.sqrt_pos.mpr (hs i)]
end BN
