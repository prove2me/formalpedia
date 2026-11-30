-- Prove2me | solution 1 for GlobalTheory.SeqCx.LinkSplit.pad_restr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:05:20.888201+00:00
-- url     : https://prove2.me/submissions/f4e23680-518b-431c-bb06-816b01fe1d3e

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_74.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsGLSplitSeqStandardOfStableRangeLe
import Definitions.hex_8c.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainExactAtMapIff
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SubClosedSplitSeqAndUniSeqWithMemIff
import Definitions.hex_71.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtLinkInSplitSeqOfExactAtSplitSeq
import Theorems.hex_e1.hex_7c.Thm_GlobalTheory_SeqCx_LinkSplit_pad_apply_lt
import Theorems.hex_57.hex_0a.Thm_GlobalTheory_SeqCx_LinkSplit_pad_apply_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.LinkSplit
variable {R : Type} [CommRing R]
namespace GlobalTheory.SeqCx.LinkSplit
theorem _root_.solution {m N : ℕ} (h : m ≤ N) (y : Fin N → R) (hy : ∀ i : Fin N, m ≤ (i : ℕ) → y i = 0) :
    pad (restr h y) = y := by
  funext i
  by_cases hi : (i : ℕ) < m
  · rw [pad_apply_lt _ _ hi]; rfl
  · rw [pad_apply_ge _ _ (by omega), hy i (by omega)]
end GlobalTheory.SeqCx.LinkSplit
