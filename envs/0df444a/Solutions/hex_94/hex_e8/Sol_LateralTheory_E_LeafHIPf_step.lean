-- Prove2me | solution 1 for LateralTheory.E.LeafHIPf.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:46:05.655804+00:00
-- url     : https://prove2.me/submissions/2159a641-8e3a-4b81-a743-9dbcfd844200

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_09.hex_fe.Def_Development_EtaleCohomology_EtaleSheaves_LeafHIPf
import Theorems.hex_a5.hex_16.Thm_LateralTheory_E_LeafHIPf_eqv_isIso
import Theorems.hex_ad.hex_db.Thm_LateralTheory_E_LeafHIPf_eqvS
import Theorems.hex_51.hex_56.Thm_LateralTheory_E_LeafHIPf_over_eq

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafHIPf
namespace LateralTheory.E.LeafHIPf
theorem _root_.solution {R : Type} [CommRing R] (F : Shv R) (X : Scheme.{0}) (A : Type) [CommRing A]
    (s : Spec (CommRingCat.of A) ⟶ X) (k : 𝔸(Fin 1; X) ⟶ X) (hk : k = 𝔸(Fin 1; X) ↘ X)
    (g : pullback k s ⟶ pullback (𝟙 X) s) (hg : g ≫ pullback.snd _ _ = pullback.snd _ _)
    (hC : Eqv R (spMap (Polynomial.C : A →+* Polynomial A)) F) : Eqv R (sch.map g) F := by
  subst hk
  have P := AffineSpace.isPullback_map (n := Fin 1) s
  have hsnd : pullback.snd (𝔸(Fin 1; X) ↘ X) s = P.isoPullback.inv ≫ (((AffineSpace.SpecIso (Fin 1) (CommRingCat.of A)).hom ≫
        Spec.map (CommRingCat.ofHom (polyEquiv A).symm.toRingEquiv.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))) :=
    ((Iso.eq_inv_comp _).2 P.isoPullback_hom_snd).trans (congrArg (P.isoPullback.inv ≫ ·) (over_eq A))
  have hgeq : g = pullback.snd (𝔸(Fin 1; X) ↘ X) s ≫ inv (pullback.snd (𝟙 X) s) := by
    rw [← hg, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hI : IsIso (CommRingCat.ofHom (polyEquiv A).symm.toRingEquiv.toRingHom) :=
    (polyEquiv A).symm.toRingEquiv.toCommRingCatIso.isIso_hom
  rw [hgeq, hsnd]
  exact eqvS _ _ F (eqvS _ _ F (eqv_isIso _ F) (eqvS _ _ F (eqvS _ _ F (eqv_isIso _ F) (eqv_isIso _ F)) hC))
    (eqv_isIso _ F)
end LateralTheory.E.LeafHIPf
