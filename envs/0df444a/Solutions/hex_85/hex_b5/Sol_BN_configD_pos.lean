-- Prove2me | solution 1 for BN.configD_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:34:45.479051+00:00
-- url     : https://prove2.me/submissions/a9b891df-0ad3-426b-b819-1e8ae74d8fc2

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_ac.hex_de.Thm_BN_configH_nonneg

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (t : Fin k → ℝ) {ρ : Fin p → ℝ} (hρ : ∀ j, 0 < ρ j)
    (x : Fin p → ℝ) (i : Fin k) : 0 < configD t ρ x i :=
  lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (configH_nonneg t hρ x i))
end BN
