-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.eqv_spMap_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:45:10.25413+00:00
-- url     : https://prove2.me/submissions/271910f2-1bd9-4787-8667-16b2e89fbc23

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_1d.hex_34.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdAffPf
import Theorems.hex_e6.hex_16.Thm_P2M_LateralTheory_CohomologicalPurity_TubeCut_spMap_comp__30e37e3d423f
import Theorems.hex_89.hex_2c.Thm_P2M_LateralTheory_CohomologicalPurity_TubeCut_spMap_id__03367e7b7767
import Theorems.hex_b6.hex_12.Thm_LateralTheory_CohomologicalPurity_TubeCut_eqv_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (e : A →+* B) (he : Function.Bijective e)
    {S : Type} [CommRing S] (F : Shv S) : Eqv S (spMap e) F := by
  let E := RingEquiv.ofBijective e he
  have h1 : (E.symm : B →+* A).comp e = RingHom.id A := by ext x; exact E.symm_apply_apply x
  have h2 : e.comp (E.symm : B →+* A) = RingHom.id B := by ext x; exact E.apply_symm_apply x
  have : IsIso (spMap e) := ⟨⟨spMap (E.symm : B →+* A), by rw [← spMap_comp', h2, spMap_id'],
    by rw [← spMap_comp', h1, spMap_id']⟩⟩
  exact eqv_iso _ F
end LateralTheory.CohomologicalPurity.TubeCut
