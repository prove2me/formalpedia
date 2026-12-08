-- Prove2me | solution 2 for Formalism.MainNotions.BridgeCSB.unrealify_RL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:46:52.189531+00:00
-- url     : https://prove2.me/submissions/3a513b1c-06f6-4c1b-bc99-ae71700ff04d

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
open MeasureTheory.Measure
theorem solution (X : Mat k r) : unrealify (RL X) = X := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
