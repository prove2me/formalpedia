-- Prove2me | solution 1 for FirstPassageLinearTransport.TimeoutRecertificationRun.landingBand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T12:42:54.383536+00:00
-- url     : https://prove2.me/submissions/6cb69df3-68c4-41d4-a193-7172de43dab4

import Definitions.hex_05.hex_ce.Def_FirstPassageLinearTransport_TimeoutDensity
import Definitions.hex_24.hex_54.Def_FirstPassageLinearTransport_ShrinkingBarrierRun
import Definitions.hex_08.hex_bb.Def_FirstPassageLinearTransport_RankScaledLoss
import Definitions.hex_43.hex_a3.Def_FirstPassageLinearTransport_TimeoutRun
import Theorems.hex_15.hex_e4.Thm_FirstPassageLinearTransport_TimeoutRecertificationRun_elapsed_pos
import Theorems.hex_c9.hex_95.Thm_FirstPassageLinearTransport_TimeoutRecertificationRun_directFirstPassage
import Theorems.hex_08.hex_33.Thm_FirstPassageLinearTransport_CertifiedRankChain_directFirstPassage
import Theorems.hex_ce.hex_5d.Thm_FirstPassageLinearTransport_RecertificationRun_elapsed_pos
import Theorems.hex_84.hex_2e.Thm_FirstPassageLinearTransport_ShrinkingRecertificationRun_directFirstPassage
import Theorems.hex_32.hex_ea.Thm_FirstPassageLinearTransport_ShrinkingRecertificationRun_elapsed_pos
import Theorems.hex_35.hex_8e.Thm_FirstPassageLinearTransport_firstPassage_band


set_option autoImplicit true
open FirstPassageLinearTransport
noncomputable section
namespace FirstPassageLinearTransport
namespace TimeoutRecertificationRun
theorem _root_.solution
    {P : TimeoutHighRunData} {K₀ : ℝ} {L M S n elapsed q : ℕ}
    (hrun : TimeoutRecertificationRun P K₀ L M S n elapsed q) :
    2 ^ q < 2 * orbit elapsed n ∧ orbit elapsed n ≤ 2 ^ q :=
  firstPassage_band hrun.elapsed_pos hrun.directFirstPassage
end TimeoutRecertificationRun
end FirstPassageLinearTransport
