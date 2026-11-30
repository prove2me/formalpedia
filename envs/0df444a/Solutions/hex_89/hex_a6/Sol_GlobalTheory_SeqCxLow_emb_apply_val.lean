-- Prove2me | solution 1 for GlobalTheory.SeqCxLow.emb_apply_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:44:00.062719+00:00
-- url     : https://prove2.me/submissions/f0e215c5-eb1f-4c43-b478-e787e354170c

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_8c.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainExactAtMapIff
import Definitions.hex_c7.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtUnimodularSeqsOfLinkNilCoordSubspace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory GlobalTheory.SeqCxLow
namespace GlobalTheory.SeqCxLow
theorem _root_.solution {R : Type} [CommRing R] {m : ℕ} (v : Fin m → R) (k : Fin m) :
    emb R m v (k : ℕ) = v k := by
  simp [emb, Finsupp.mapDomain_apply Fin.val_injective]
end GlobalTheory.SeqCxLow
