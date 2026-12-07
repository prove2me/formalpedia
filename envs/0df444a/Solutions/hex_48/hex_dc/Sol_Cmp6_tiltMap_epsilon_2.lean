-- Prove2me | solution 2 for Cmp6.tiltMap_epsilon
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:23.053642+00:00
-- url     : https://prove2.me/submissions/dc84099b-148e-4fb0-8f03-dff82dea9ac5

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_c4.hex_7a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_PrimitiveEpsilon_UntiltEpsilonEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]
theorem solution : Formalism.Per6.tiltMap l (eps0 l).1 = epsilon l := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
