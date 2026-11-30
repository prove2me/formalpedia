-- Prove2me | solution 1 for FirstPassageLinearTransport.shrinkingFirstBadSourcesAtRank_subset_transport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:53:40.992834+00:00
-- url     : https://prove2.me/submissions/449514fc-1953-4beb-ba59-be66c511b8db

import Definitions.hex_61.hex_88.Def_FirstPassageLinearTransport_ShrinkingSchedules
import Definitions.hex_55.hex_b4.Def_FirstPassageLinearTransport_TimeSupportTransport
import Definitions.hex_da.hex_59.Def_FirstPassageLinearTransport_ShrinkingFirstBad
import Theorems.hex_79.hex_d6.Thm_FirstPassageLinearTransport_mem_shrinkingFirstBadSourcesAtRank
import Theorems.hex_08.hex_33.Thm_FirstPassageLinearTransport_CertifiedRankChain_directFirstPassage
import Theorems.hex_ac.hex_1f.Thm_FirstPassageLinearTransport_CertifiedRankChain_scaledReverseLoss_le
import Theorems.hex_5a.hex_f3.Thm_FirstPassageLinearTransport_MixedRecertificationRun_toCertifiedRankChain
import Theorems.hex_80.hex_0f.Thm_FirstPassageLinearTransport_RecertificationRun_toCertifiedRankChain
import Theorems.hex_84.hex_2e.Thm_FirstPassageLinearTransport_ShrinkingRecertificationRun_directFirstPassage
import Theorems.hex_6c.hex_9d.Thm_FirstPassageLinearTransport_ShrinkingRecertificationRun_elapsed_le_horizon
import Theorems.hex_70.hex_ea.Thm_FirstPassageLinearTransport_ShrinkingRecertificationRun_toMixed
import Theorems.hex_93.hex_1e.Thm_FirstPassageLinearTransport_StageSetup_lowerTolerance_M0
import Theorems.hex_34.hex_01.Thm_FirstPassageLinearTransport_boolParityCode_eq_word
import Theorems.hex_d9.hex_17.Thm_FirstPassageLinearTransport_mem_dyadicShell
import Theorems.hex_46.hex_5c.Thm_FirstPassageLinearTransport_mem_firstBadLandingEnvelope
import Theorems.hex_5b.hex_f5.Thm_FirstPassageLinearTransport_mem_generatedFirstBadSources
import Theorems.hex_58.hex_db.Thm_FirstPassageLinearTransport_mem_landingBad
import Theorems.hex_4a.hex_2e.Thm_FirstPassageLinearTransport_mem_lossFilteredTaggedFiber
import Theorems.hex_7a.hex_bb.Thm_FirstPassageLinearTransport_mem_lossFilteredTransportedSources
import Theorems.hex_8f.hex_2a.Thm_FirstPassageLinearTransport_mem_lossFilteredTransportedSourcesAtTimes
import Theorems.hex_b0.hex_04.Thm_FirstPassageLinearTransport_mem_prefixBad
import Theorems.hex_ff.hex_0d.Thm_FirstPassageLinearTransport_mem_shrinkingFeasibleTimes
import Theorems.hex_ad.hex_12.Thm_FirstPassageLinearTransport_mem_taggedFiber
import Theorems.hex_ed.hex_2f.Thm_FirstPassageLinearTransport_mem_transportedSources
import Theorems.hex_1e.hex_27.Thm_FirstPassageLinearTransport_oddCount_zero
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_a8.hex_93.Thm_FirstPassageLinearTransport_rawOrbit_zero
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
import Theorems.hex_24.hex_99.Thm_FirstPassageLinearTransport_shrinkingHighSetup_M0
attribute [local simp] FirstPassageLinearTransport.StageSetup.lowerTolerance_M0
attribute [local simp] FirstPassageLinearTransport.boolParityCode_eq_word
attribute [local simp] FirstPassageLinearTransport.mem_dyadicShell
attribute [local simp] FirstPassageLinearTransport.mem_firstBadLandingEnvelope
attribute [local simp] FirstPassageLinearTransport.mem_generatedFirstBadSources
attribute [local simp] FirstPassageLinearTransport.mem_landingBad
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTaggedFiber
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTransportedSources
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTransportedSourcesAtTimes
attribute [local simp] FirstPassageLinearTransport.mem_prefixBad
attribute [local simp] FirstPassageLinearTransport.mem_shrinkingFeasibleTimes
attribute [local simp] FirstPassageLinearTransport.mem_taggedFiber
attribute [local simp] FirstPassageLinearTransport.mem_transportedSources
attribute [local simp] FirstPassageLinearTransport.oddCount_zero
attribute [local simp] FirstPassageLinearTransport.orbit_zero
attribute [local simp] FirstPassageLinearTransport.parityBit_zero
attribute [local simp] FirstPassageLinearTransport.rawOrbit_zero
attribute [local simp] FirstPassageLinearTransport.shortcut_zero
attribute [local simp] FirstPassageLinearTransport.shrinkingHighSetup_M0


attribute [local simp] FirstPassageLinearTransport.mem_shrinkingFirstBadSourcesAtRank

set_option autoImplicit true
open FirstPassageLinearTransport
open scoped BigOperators
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution
    (P : ShrinkingBarrierRunData) {M S q : ℕ} :
    shrinkingFirstBadSourcesAtRank P M S q ⊆
      lossFilteredTransportedSourcesAtTimes M (2 ^ q)
        (shrinkingFeasibleTimes P M S q)
        (landingBad q (shrinkingTargetTolerance P M S q))
        (((q + 2 : ℕ) : ℚ) / P.rStar) := by
  classical
  intro n hn
  rcases mem_shrinkingFirstBadSourcesAtRank.mp hn with
    ⟨hnShell, h, hrun, hbad⟩
  apply mem_lossFilteredTransportedSourcesAtTimes.mpr
  refine ⟨hnShell, h, ?_, hrun.directFirstPassage, hbad, ?_⟩
  · apply mem_shrinkingFeasibleTimes.mpr
    exact ⟨hrun.elapsed_le_horizon, n, hnShell, hrun⟩
  · exact (hrun.toMixed.toCertifiedRankChain P.rStar_pos).scaledReverseLoss_le
      P.rStar_pos
end FirstPassageLinearTransport
