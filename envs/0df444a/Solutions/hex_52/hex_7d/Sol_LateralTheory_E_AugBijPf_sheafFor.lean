-- Prove2me | solution 1 for LateralTheory.E.AugBijPf.sheafFor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:07:25.826537+00:00
-- url     : https://prove2.me/submissions/9853a8ff-61e7-4684-8957-bdca519cbd15

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AugBijPf
namespace LateralTheory.E.AugBijPf
theorem _root_.solution {R : Type} [CommRing R] (F : Shv R) {T : Scheme.{0}} {ι : Type} {V : ι → Scheme.{0}} (g : ∀ i, V i ⟶ T)
    (he : ∀ i, Etale (g i)) (hs : ∀ t : T, ∃ i, ∃ v : V i, (g i).base v = t) :
    (Presieve.ofArrows V g).IsSheafFor (F.obj ⋙ forget (ModuleCat.{1} (ULift.{1} R))) := by
  have h1 : Presheaf.IsSheaf Scheme.etaleTopology.{0} (F.obj ⋙ forget (ModuleCat.{1} (ULift.{1} R))) :=
    (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat.{1} (ULift.{1} R)))).1 F.property
  have h2 := (isSheaf_iff_isSheaf_of_type _ _).1 h1
  refine Presieve.IsSheaf.isSheafFor_of_mem_precoverage (J := Scheme.precoverage @Etale) h2 ?_
  exact (Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).2 ⟨fun x => by obtain ⟨i, v, hv⟩ := hs x; exact ⟨i, v, hv⟩, he⟩
end LateralTheory.E.AugBijPf
