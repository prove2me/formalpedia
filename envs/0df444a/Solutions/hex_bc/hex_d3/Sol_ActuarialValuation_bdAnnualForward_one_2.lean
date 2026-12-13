-- Prove2me | solution 2 for ActuarialValuation.bdAnnualForward_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:27.299479+00:00
-- url     : https://prove2.me/submissions/a8ede29f-f018-4935-b614-af8c6a0987fc

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_44.hex_c8.Def_actuarial_bdAnnualForward
import Definitions.hex_3c.hex_f0.Def_actuarial_bdForwardGross
open ActuarialValuation
theorem solution (D : ℕ → ℝ) (t : ℕ) : bdAnnualForward D t = bdForwardGross D t (t+1)-1 := by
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
  | (try unfold bdAnnualForward; try unfold bdForwardGross; first | rfl | simp_all | ring | omega | grind | aesop)
