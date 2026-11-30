-- Prove2me | solution 1 for FirstPassageLinearTransport.ShrinkingRecertificationRun.directFirstPassage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:48:51.99066+00:00
-- url     : https://prove2.me/submissions/2acc9f24-9968-4955-a572-1ae61b0ab482

import Definitions.hex_5c.hex_87.Def_FirstPassageLinearTransport_ShrinkingBarrierCore
import Definitions.hex_7c.hex_88.Def_FirstPassageLinearTransport_TwoRegimeClock
import Definitions.hex_24.hex_54.Def_FirstPassageLinearTransport_ShrinkingBarrierRun
import Theorems.hex_70.hex_ea.Thm_FirstPassageLinearTransport_ShrinkingRecertificationRun_toMixed
import Theorems.hex_08.hex_33.Thm_FirstPassageLinearTransport_CertifiedRankChain_directFirstPassage
import Theorems.hex_5a.hex_f3.Thm_FirstPassageLinearTransport_MixedRecertificationRun_toCertifiedRankChain
import Theorems.hex_80.hex_0f.Thm_FirstPassageLinearTransport_RecertificationRun_toCertifiedRankChain


set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real
noncomputable section
namespace FirstPassageLinearTransport
namespace ShrinkingRecertificationRun
theorem _root_.solution
    {P : ShrinkingBarrierRunData} {M S n elapsed q : ℕ}
    (hrun : ShrinkingRecertificationRun P M S n elapsed q) :
    IsFirstPassage (2 ^ q) n elapsed :=
  (hrun.toMixed.toCertifiedRankChain P.rStar_pos).directFirstPassage
end ShrinkingRecertificationRun
end FirstPassageLinearTransport
