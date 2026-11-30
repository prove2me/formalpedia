-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.prd_pull_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:44:15.134133+00:00
-- url     : https://prove2.me/submissions/d5f093ef-d977-4133-bc4a-04b507b69aad

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_1f.hex_00.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdRingPf
import Theorems.hex_3a.hex_a2.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_spMap_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (hg : Function.Bijective g) (q : ℕ)
    (i n : ℤ) : Function.Bijective (pull _ (spMap g) (tw q i) n) := by
  let e := RingEquiv.ofBijective g hg
  have hid : ∀ (T : Type) [CommRing T], spMap (RingHom.id T) = 𝟙 _ := fun T _ => by
    change sch.map _ = _
    rw [CommRingCat.ofHom_id, Spec.map_id, CategoryTheory.Functor.map_id]
  have h1 : spMap g ≫ spMap (e.symm : S →+* R) = 𝟙 _ := by
    rw [prd_spMap_comp]
    have : g.comp (e.symm : S →+* R) = RingHom.id S := by ext x; exact e.apply_symm_apply x
    rw [this, hid]
  have h2 : spMap (e.symm : S →+* R) ≫ spMap g = 𝟙 _ := by
    rw [prd_spMap_comp]
    have : (e.symm : S →+* R).comp g = RingHom.id R := by ext x; exact e.symm_apply_apply x
    rw [this, hid]
  refine Function.bijective_iff_has_inverse.2 ⟨pull _ (spMap (e.symm : S →+* R)) (tw q i) n, fun x => ?_, fun x => ?_⟩
  · rw [← pull_comp, h2, pull_id]
  · rw [← pull_comp, h1, pull_id]
end LateralTheory.CohomologicalPurity.TubeCut
