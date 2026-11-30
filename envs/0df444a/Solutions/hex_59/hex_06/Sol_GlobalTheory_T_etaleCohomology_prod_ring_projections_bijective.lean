-- Prove2me | solution 1 for GlobalTheory.T.etaleCohomology_prod_ring_projections_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:43:30.861613+00:00
-- url     : https://prove2.me/submissions/7d7eaed7-fd3d-4cb4-82fb-5183a4ff9de6

import Mathlib
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_2e.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijectiveStatement
import Theorems.hex_d8.hex_d0.Thm_GlobalTheory_EtC_ProdCoh_ht_prod_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) (A B : Type) [CommRing A] [CommRing B] (n i : ℤ), Function.Bijective (fun x : Ht q (sp (A × B)) n i => (pull _ (spMap (RingHom.fst A B)) _ _ x, pull _ (spMap (RingHom.snd A B)) _ _ x)) := by
  first | (exact @GlobalTheory.EtC.ProdCoh.ht_prod_bijective) | (exact GlobalTheory.EtC.ProdCoh.ht_prod_bijective) | (intros; apply GlobalTheory.EtC.ProdCoh.ht_prod_bijective  <;> assumption)
end _root_.GlobalTheory.T
