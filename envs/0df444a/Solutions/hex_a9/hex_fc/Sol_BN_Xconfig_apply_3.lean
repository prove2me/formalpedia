-- Prove2me | solution 3 for BN.Xconfig_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:30.768958+00:00
-- url     : https://prove2.me/submissions/cd122638-d746-43ac-815a-fc265bcced95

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
theorem solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (a b : ConfigIdx k p) :
    Xconfig s t ρ x a b = configVec s t ρ x a ⬝ᵥ configVec s t ρ x b := by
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
  | (try unfold Xconfig; try unfold configVec; first | rfl | simp_all | ring | omega | grind | aesop)
