-- Prove2me | solution 1 for BN.idxZ0_ne_idxY
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:38:25.220407+00:00
-- url     : https://prove2.me/submissions/2352c577-bfb5-43eb-bfb6-8ddecb8c616f

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_03.hex_ed.Thm_BN_idxZ0_lt_idxY

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (j : Fin p) : (idxZ0 : ConfigIdx k p) ≠ idxY j :=
  (idxZ0_lt_idxY j).ne
end BN
