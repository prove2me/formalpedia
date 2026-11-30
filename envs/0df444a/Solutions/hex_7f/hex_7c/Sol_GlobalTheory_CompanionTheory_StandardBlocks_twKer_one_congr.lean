-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StandardBlocks.twKer_one_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:31:10.15562+00:00
-- url     : https://prove2.me/submissions/2b8ad517-25f2-4bde-af1d-fd72a24f5c50

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_fe.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardBlocksExponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StandardBlocks
namespace GlobalTheory.CompanionTheory.StandardBlocks
theorem _root_.solution {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) {N N' : Subgroup G} (h : N = N') : twKer π N 1 = twKer π N' 1 := by
  subst h
  rfl
end GlobalTheory.CompanionTheory.StandardBlocks
