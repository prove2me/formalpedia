-- Prove2me | solution 1 for BN.Xconfig_z0_y
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:32:30.383556+00:00
-- url     : https://prove2.me/submissions/1028d2a7-b22e-4094-9886-56df1e9f11a9

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_50.hex_22.Thm_BN_configVec_z0
import Theorems.hex_72.hex_85.Thm_BN_configVec_y
import Theorems.hex_a9.hex_fc.Thm_BN_Xconfig_apply
import Theorems.hex_99.hex_b8.Thm_BN_z0_dot_yVec

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (j : Fin p) :
    Xconfig s t ρ x idxZ0 (idxY j) = Real.sqrt (ρ j) * x j := by
  rw [Xconfig_apply, configVec_z0, configVec_y, z0_dot_yVec]
end BN
