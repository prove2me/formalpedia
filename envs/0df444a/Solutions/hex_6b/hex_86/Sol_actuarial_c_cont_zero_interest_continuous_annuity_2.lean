-- Prove2me | solution 2 for actuarial_c_cont_zero_interest_continuous_annuity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:58.520761+00:00
-- url     : https://prove2.me/submissions/17379602-93a5-4d3a-9e74-4fe0ef745fcb

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_de.hex_db.Def_actuarial_c_cont_exposure
import Definitions.hex_6c.hex_ab.Def_actuarial_c_cont_continuousAnnuityPV

open ActuarialAssurances.Continuous

open MeasureTheory
theorem solution (n t : ℝ) :
    continuousAnnuityPV n 0 t = exposure n t := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold continuousAnnuityPV; try unfold exposure; first | fun_prop | continuity | measurability | simp_all | aesop)
