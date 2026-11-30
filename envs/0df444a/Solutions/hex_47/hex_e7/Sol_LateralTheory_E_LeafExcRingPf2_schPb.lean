-- Prove2me | solution 1 for LateralTheory.E.LeafExcRingPf2.schPb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:32:20.141249+00:00
-- url     : https://prove2.me/submissions/2ce63149-ebe2-4cf7-b869-d14aa617dc70

import Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
import Definitions.hex_60.hex_1a.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcRingPf2
open LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcRingPf
namespace LateralTheory.E.LeafExcRingPf2
theorem _root_.solution {X Y : Scheme.{0}} (g : Y ⟶ X) (U : X.Opens) :
    IsPullback (sch.map (g ∣_ U)) (sch.map (g ⁻¹ᵁ U).ι) (sch.map U.ι) (sch.map g) := by
  haveI : PreservesLimit (cospan U.ι g) (yoneda ⋙ SimplicialObject.const PSh) := inferInstance
  exact (isPullback_morphismRestrict g U).map (yoneda ⋙ SimplicialObject.const PSh)
end LateralTheory.E.LeafExcRingPf2
