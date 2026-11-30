-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.sec_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:34:43.97893+00:00
-- url     : https://prove2.me/submissions/9a2faa0d-fff8-4c98-97be-97f997179de8

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
import Theorems.hex_18.hex_2b.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_isSheaf_types

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
namespace LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
theorem _root_.solution {R : Type} [CommRing R] (F : Shv R) {U : Scheme.{0}} (S : Sieve U) (hS : S ∈ Scheme.etaleTopology U)
    (a b : Sec F U) (h : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ U), S f → Sec.res f a = Sec.res f b) : a = b :=
  ((isSheaf_types F) S hS).isSeparatedFor.ext (fun _ f hf => h f hf)
end LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
