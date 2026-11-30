-- Prove2me | solution 3 for BN.Xconfig_z0_z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:55:37.543128+00:00
-- url     : https://prove2.me/submissions/f3805044-2eda-44d6-825d-8326b08a41df

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_50.hex_22.Thm_BN_configVec_z0
import Theorems.hex_d6.hex_c5.Thm_BN_configVec_z
import Theorems.hex_a9.hex_fc.Thm_BN_Xconfig_apply
import Theorems.hex_66.hex_6b.Thm_BN_z0_dot_zVec

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (i : Fin k) :
    Xconfig s t ρ x idxZ0 (idxZ i) = -Real.sqrt (s i) := by
  rw [Xconfig_apply, configVec_z0, configVec_z, z0_dot_zVec]
end BN
