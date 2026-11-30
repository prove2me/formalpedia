-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StandardBlocks.blk_stdBlocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:04:24.747513+00:00
-- url     : https://prove2.me/submissions/1fdbed30-87f9-4ce0-af50-fc2673293644

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_fe.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardBlocksExponent
import Theorems.hex_66.hex_d6.Thm_GlobalTheory_CompanionTheory_StandardBlocks_stdBlocks_one
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
theorem _root_.solution {n : ℕ} (hd : ∑ _a : Fin n, 1 = n) (i : Fin n) :
    blk (stdBlocks (fun _ : Fin n => 1) hd) i = i := by
  obtain ⟨⟨a, p⟩, rfl⟩ := (stdBlocks (fun _ : Fin n => 1) hd).surjective i
  rw [blk_apply]
  exact (stdBlocks_one hd a p).symm
end GlobalTheory.CompanionTheory.StandardBlocks
