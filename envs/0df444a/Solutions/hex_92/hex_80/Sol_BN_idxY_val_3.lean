-- Prove2me | solution 3 for BN.idxY_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:02.557627+00:00
-- url     : https://prove2.me/submissions/64a83ad9-5658-4d86-913f-561dc487e6c1

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
theorem solution (j : Fin p) : (idxY (k := k) j).val = k + 1 + j.val := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold val; try unfold j.val; first | rfl | simp_all | ring | omega | grind | aesop)
