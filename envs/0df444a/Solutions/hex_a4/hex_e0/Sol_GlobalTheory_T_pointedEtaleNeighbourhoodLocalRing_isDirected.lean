-- Prove2me | solution 1 for GlobalTheory.T.pointedEtaleNeighbourhoodLocalRing_isDirected
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:19.537118+00:00
-- url     : https://prove2.me/submissions/56a465f9-7029-490e-80d1-0b48e2543218

import Mathlib
import Definitions.hex_a6.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNeighbourhoodLocalRingIsDirected
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_29.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNeighbourhoodLocalRingIsDirectedStatement
import Theorems.hex_4c.hex_af.Thm_GlobalTheory_Henselisation_etNbhd_isDirected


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R], IsDirected (EtNbhd R) (· ≤ ·) := by
  first | exact @GlobalTheory.Henselisation.etNbhd_isDirected | exact GlobalTheory.Henselisation.etNbhd_isDirected | (intros; apply GlobalTheory.Henselisation.etNbhd_isDirected <;> assumption)
end _root_.GlobalTheory.T
