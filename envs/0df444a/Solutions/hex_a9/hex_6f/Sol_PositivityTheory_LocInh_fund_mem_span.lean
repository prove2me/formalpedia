-- Prove2me | solution 1 for PositivityTheory.LocInh.fund_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:59:57.00836+00:00
-- url     : https://prove2.me/submissions/4a7919c4-1d27-4812-9865-c3a0316e38ec

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_3f.hex_f7.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace PositivityTheory.LocInh
theorem _root_.solution {R : Type} [CommRing R] {w u T T' z : R} {m n : ℕ} (hT : T' = T)
    (h : w = u ^ m * T' ^ n * z) : w ∈ Ideal.span {T ^ n} :=
  Ideal.mem_span_singleton'.2 ⟨u ^ m * z, by rw [h, hT]; ring⟩
end PositivityTheory.LocInh
