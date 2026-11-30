-- Prove2me | solution 1 for GlobalTheory.T.flat_localRing_pointedEtaleNeighbourhood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:48:41.153177+00:00
-- url     : https://prove2.me/submissions/f4204244-a143-48ca-b663-7517d9def12d

import Mathlib
import Definitions.hex_9c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalRingPointedEtaleNeighbourhood
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_8d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalRingPointedEtaleNeighbourhoodStatement
import Theorems.hex_02.hex_52.Thm_GlobalTheory_Henselisation_EtNbhd_flat_B


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] (i : EtNbhd R), Module.Flat R i.B := by
  first | exact @GlobalTheory.Henselisation.EtNbhd.flat_B | exact GlobalTheory.Henselisation.EtNbhd.flat_B | (intros; apply GlobalTheory.Henselisation.EtNbhd.flat_B <;> assumption)
end _root_.GlobalTheory.T
