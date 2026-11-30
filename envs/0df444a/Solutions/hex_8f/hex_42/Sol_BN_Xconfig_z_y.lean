-- Prove2me | solution 1 for BN.Xconfig_z_y
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:56:42.439872+00:00
-- url     : https://prove2.me/submissions/4ea1a2a6-dd78-4e04-a088-c9bcd002ae90

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_d6.hex_c5.Thm_BN_configVec_z
import Theorems.hex_72.hex_85.Thm_BN_configVec_y
import Theorems.hex_a9.hex_fc.Thm_BN_Xconfig_apply
import Theorems.hex_e7.hex_78.Thm_BN_zVec_dot_yVec

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (i : Fin k) (j : Fin p) :
    Xconfig s t ρ x (idxZ i) (idxY j) =
      Real.sqrt (s i) * Real.sqrt (ρ j) * (t i - x j) := by
  rw [Xconfig_apply, configVec_z, configVec_y, zVec_dot_yVec]
end BN
