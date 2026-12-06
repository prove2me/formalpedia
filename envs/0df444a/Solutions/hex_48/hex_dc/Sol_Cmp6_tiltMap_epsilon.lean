-- Prove2me | solution 1 for Cmp6.tiltMap_epsilon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:17:30.351628+00:00
-- url     : https://prove2.me/submissions/26030f61-c808-4b3d-bf49-b3ccdee6c1ba

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_c4.hex_7a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_PrimitiveEpsilon_UntiltEpsilonEqOne
import Theorems.hex_cc.hex_6d.Thm_P2M_PositivityTheory_LocInh_tiltMap__O_0d4b2c115c25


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
namespace Cmp6
theorem _root_.solution : Formalism.Per6.tiltMap l (eps0 l).1 = epsilon l := PositivityTheory.LocInh.tiltMap_εO
end Cmp6
