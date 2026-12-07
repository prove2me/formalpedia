-- Prove2me | solution 2 for CompanionTheory.ThKR.Sieg.Heis.mul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:50.489534+00:00
-- url     : https://prove2.me/submissions/f16b1475-a51b-45d8-b678-ffeb52ada621

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_UnipotentAdelicQuotients_HaarProductClosedCompact
import Definitions.hex_8f.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarProductClosedCompactHolds
import Definitions.hex_c9.hex_fb.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory MeasureTheory.Measure Topology Set
open scoped NNReal ENNReal Pointwise
open CompanionTheory CompanionTheory.ThKR CompanionTheory.ThKR.Sieg
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
variable (β : A →+ A →+ B)
theorem solution (x y : Heis β) : x * y = (x.1 + y.1, x.2 + y.2 + β x.1 y.1) := by 
  rfl
