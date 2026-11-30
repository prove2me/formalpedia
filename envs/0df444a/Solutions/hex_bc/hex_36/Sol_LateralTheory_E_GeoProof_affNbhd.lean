-- Prove2me | solution 1 for LateralTheory.E.GeoProof.affNbhd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T23:05:44.89637+00:00
-- url     : https://prove2.me/submissions/6d2fe2af-747c-41f0-b47f-670800d36a3c

import Definitions.hex_c3.hex_01.Def_Development_EtaleCohomology_EtaleSheaves_BridgeYfiPf
import Definitions.hex_7a.hex_1e.Def_Development_EtaleCohomology_EtaleSheaves_GeoProof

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
open LateralTheory LateralTheory.E LateralTheory.E.GeoProof
open LateralTheory.E.E4 LateralTheory.E.Bridge_yfiPf
namespace LateralTheory.E.GeoProof
theorem _root_.solution {B : Scheme.{0}} (U : B.Etale) (u : U.left) :
    ∃ (U' : B.Etale) (a : U' ⟶ U) (R : CommRingCat.{0}) (_ : U'.left ≅ Spec R) (u' : U'.left), a.left u' = u := by
  let f := U.left.affineCover.f (U.left.affineCover.idx u)
  have : IsOpenImmersion f := U.left.affineCover.map_prop _
  refine ⟨Scheme.Etale.mk (f ≫ U.hom), MorphismProperty.Over.homMk f rfl trivial, _, Iso.refl _, ?_⟩
  exact U.left.affineCover.covers u
end LateralTheory.E.GeoProof
