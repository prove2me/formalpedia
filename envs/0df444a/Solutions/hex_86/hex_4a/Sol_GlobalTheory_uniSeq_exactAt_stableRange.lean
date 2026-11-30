-- Prove2me | solution 1 for GlobalTheory.uniSeq_exactAt_stableRange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:03:54.40064+00:00
-- url     : https://prove2.me/submissions/bcf7403d-0d33-4533-97a6-dc2dba6e8b14

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_ca.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtUnimodularSeqsOfAddStableRankLe
import Definitions.hex_22.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_UnimodularSeqComplexExactAtOfAddStableRankLe
import Theorems.hex_e9.hex_bb.Thm_GlobalTheory_T_exactAt_unimodularSeqs_of_add_stableRank_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (R : Type) [CommRing R] (s : ℕ), StableRangeLe R s →
    ∀ m q : ℕ, q + s ≤ m → ExactAt (uniSeq R m) q :=
  GlobalTheory.T.exactAt_unimodularSeqs_of_add_stableRank_le
end GlobalTheory
