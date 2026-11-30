-- Prove2me | solution 1 for GlobalTheory.Henselisation.flat_hens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:05:06.517543+00:00
-- url     : https://prove2.me/submissions/4dbf7d38-d4e9-47eb-818a-34cd839be257

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingToHenselisationAlgebraMapStatement
import Definitions.hex_97.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingToHenselisationInjectiveOfNbhdStatement
import Definitions.hex_29.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNeighbourhoodLocalRingIsDirectedStatement
import Definitions.hex_8d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalRingPointedEtaleNeighbourhoodStatement
import Definitions.hex_8c.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHens
import Theorems.hex_10.hex_51.Thm_GlobalTheory_Henselisation_flat_hens_of_stages
import Theorems.hex_04.hex_e1.Thm_GlobalTheory_T_etaleNbhdLocalRingToHenselisation_algebraMap
import Theorems.hex_fe.hex_f1.Thm_GlobalTheory_T_etaleNbhdLocalRingToHenselisation_injective_of_nbhd
import Theorems.hex_b1.hex_39.Thm_GlobalTheory_T_flat_localRing_pointedEtaleNeighbourhood
import Theorems.hex_a4.hex_e0.Thm_GlobalTheory_T_pointedEtaleNeighbourhoodLocalRing_isDirected


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
noncomputable section
open GlobalTheory GlobalTheory.Henselisation
variable {R : Type} [CommRing R] [IsLocalRing R]
namespace GlobalTheory.Henselisation
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R], Module.Flat R (Hens R) :=
  fun R _ _ => flat_hens_of_stages (GlobalTheory.T.pointedEtaleNeighbourhoodLocalRing_isDirected R) (GlobalTheory.T.etaleNbhdLocalRingToHenselisation_injective_of_nbhd R) (GlobalTheory.T.etaleNbhdLocalRingToHenselisation_algebraMap R) (GlobalTheory.T.flat_localRing_pointedEtaleNeighbourhood R)
end GlobalTheory.Henselisation
