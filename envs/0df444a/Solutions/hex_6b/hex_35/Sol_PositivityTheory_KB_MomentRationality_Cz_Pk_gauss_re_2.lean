-- Prove2me | solution 2 for PositivityTheory.KB.MomentRationality.Cz.Pk.gauss_re
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:14.995419+00:00
-- url     : https://prove2.me/submissions/f621e080-7217-462e-84a3-9b5d73f933af

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_UmatUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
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
theorem solution (z : GaussianInt) : (z : ℂ).re = z.re := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
