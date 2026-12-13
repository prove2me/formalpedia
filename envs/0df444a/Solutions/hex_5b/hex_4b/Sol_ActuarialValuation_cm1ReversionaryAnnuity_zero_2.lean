-- Prove2me | solution 2 for ActuarialValuation.cm1ReversionaryAnnuity_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:40.447066+00:00
-- url     : https://prove2.me/submissions/edba4b41-9cb7-4c54-a377-b2b8b8a4e810

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_e9.hex_63.Def_actuarial_cm1ReversionaryAnnuity
open ActuarialValuation
theorem solution (discount pY both : ℕ → ℝ) : cm1ReversionaryAnnuity discount pY both 0 = 0 := by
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
  | (try unfold cm1ReversionaryAnnuity; try unfold discount; try unfold both; first | rfl | simp_all | ring | omega | grind | aesop)
