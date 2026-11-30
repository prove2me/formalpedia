-- Prove2me | solution 1 for GlobalTheory.Henselisation.LocalLimit.nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:01:08.219516+00:00
-- url     : https://prove2.me/submissions/8d95bd1e-b1eb-4ef8-a0eb-3b680d37d764

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_29.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNeighbourhoodLocalRingIsDirectedStatement
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingTransitionMapIsLocalHomInjectiStatement
import Definitions.hex_71.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNbhdTransitionMapDirectedSystemStatement
import Definitions.hex_1f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HensIsLocalRingAndIsLocalHomOf
import Theorems.hex_4d.hex_af.Thm_GlobalTheory_Henselisation_LocalLimit_of_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
noncomputable section
open GlobalTheory GlobalTheory.Henselisation
open GlobalTheory.Henselisation.LocalLimit
variable {R : Type} [CommRing R] [IsLocalRing R]
namespace GlobalTheory.Henselisation.LocalLimit
theorem _root_.solution : Nontrivial (Hens R) := by
  refine nontrivial_of_ne (1 : Hens R) 0 ?_
  intro h
  rw [← map_one (Hens.of (EtNbhd.base (R := R))), ← map_zero (Hens.of (EtNbhd.base (R := R)))] at h
  exact one_ne_zero (of_injective _ h)
end GlobalTheory.Henselisation.LocalLimit
