-- Prove2me | solution 1 for P2M_GlobalTheory_T_henselianLocalRing_hens__b30a650aa50a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:18:41.384547+00:00
-- url     : https://prove2.me/submissions/96aff545-9f10-468f-9591-4a26ef60fcc9

import Mathlib
import Definitions.hex_58.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianLocalRingHens
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_3c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianLocalRingHensStatement
import Theorems.hex_18.hex_88.Thm_GlobalTheory_Henselisation_henselianLocalRing_hens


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R], HenselianLocalRing (Hens R) := by
  first | exact @GlobalTheory.Henselisation.henselianLocalRing_hens | exact GlobalTheory.Henselisation.henselianLocalRing_hens | (intros; apply GlobalTheory.Henselisation.henselianLocalRing_hens <;> assumption)
end _root_.GlobalTheory.T
