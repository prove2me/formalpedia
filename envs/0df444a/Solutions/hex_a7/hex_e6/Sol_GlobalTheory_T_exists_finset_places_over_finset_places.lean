-- Prove2me | solution 1 for GlobalTheory.T.exists_finset_places_over_finset_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:39:11.310716+00:00
-- url     : https://prove2.me/submissions/92cffcb1-bf3b-4899-9e8d-5476234f664e

import Mathlib
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetPlacesOverFinsetPlaces
import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_42.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocUnitApply
import Definitions.hex_bf.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetPlacesOverFinsetPlacesStatement
import Theorems.hex_41.hex_a8.Thm_GlobalTheory_PlacesOver_places_over_finset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.NormCompat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] (S : Finset (HeightOneSpectrum (𝓞 E))), ∃ T : Finset (HeightOneSpectrum (𝓞 K)), ∀ w, w ∈ T ↔ ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 E) (𝓞 K)) = v.asIdeal := by
  first | exact @GlobalTheory.PlacesOver.places_over_finset | exact GlobalTheory.PlacesOver.places_over_finset | (intros; apply GlobalTheory.PlacesOver.places_over_finset <;> assumption)
end _root_.GlobalTheory.T
