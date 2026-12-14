-- Prove2me | solution 2 for PositivityTheory.KB.MomentRationality.Cz.Pk.cont_mt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:46:06.526482+00:00
-- url     : https://prove2.me/submissions/50db24ec-b6de-48a4-a32d-431ceee76e07

import Mathlib
import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_9b.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_ContVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}
theorem solution (w : ι) (i j : Fin N) : Continuous fun p : G ι N => mt p w i j := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
