-- Prove2me | solution 1 for LateralTheory.E.LeafHIPf.over_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:18.57627+00:00
-- url     : https://prove2.me/submissions/2334edd3-ddd8-4bf4-a588-1e979abdb86d

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_09.hex_fe.Def_Development_EtaleCohomology_EtaleSheaves_LeafHIPf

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
theorem _root_.solution (A : Type) [CommRing A] :
    (𝔸(Fin 1; Spec (CommRingCat.of A)) ↘ Spec (CommRingCat.of A)) =
      ((AffineSpace.SpecIso (Fin 1) (CommRingCat.of A)).hom ≫
        Spec.map (CommRingCat.ofHom (polyEquiv A).symm.toRingEquiv.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)) := by
  have h := AffineSpace.SpecIso_inv_over (n := Fin 1) (CommRingCat.of A)
  have e : CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A) ≫
      CommRingCat.ofHom (polyEquiv A).symm.toRingEquiv.toRingHom =
      CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin 1) A) := by
    rw [← CommRingCat.ofHom_comp]
    exact congrArg _ (RingHom.ext fun a => (polyEquiv A).symm.commutes a)
  rw [(Iso.inv_comp_eq _).1 h, Category.assoc, ← Spec.map_comp]
  erw [e]
end LateralTheory.E.LeafHIPf
