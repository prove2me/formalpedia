-- Prove2me | solution 2 for actuarial_c_cont_zero_interest_continuous_partition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:19.319718+00:00
-- url     : https://prove2.me/submissions/3b1ae81b-25af-4c59-9692-debecbde4507

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_de.hex_d8.Def_actuarial_c_cont_deathPV
import Definitions.hex_d8.hex_85.Def_actuarial_c_cont_maturityPV

open ActuarialAssurances.Continuous

open MeasureTheory
theorem solution (n t : ℝ)
    (hn : 0 ≤ n) (ht : 0 ≤ t) :
    deathPV n 0 t + maturityPV n 0 t = 1 := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold deathPV; try unfold maturityPV; first | fun_prop | continuity | measurability | simp_all | aesop)
