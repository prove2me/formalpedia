-- Prove2me | solution 1 for LateralTheory.E.FiberCover.fibMap_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:59:23.620911+00:00
-- url     : https://prove2.me/submissions/3c5eb123-561d-4d9e-80bd-686a648e0a95

import Definitions.hex_49.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LineOneCut
import Definitions.hex_a4.hex_6b.Def_Development_EtaleCohomology_EtaleSheaves_FibMapRange
import Theorems.hex_e9.hex_c0.Thm_LateralTheory_E_FiberCover_fibMap_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.FiberCover
open LateralTheory.E.LineOneCut
namespace LateralTheory.E.FiberCover
theorem _root_.solution {A : Type} [CommRing A] [IsLocalRing A] {U Z : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of A)) (ι : U ⟶ Z)
    [IsOpenImmersion ι] : IsOpenImmersion (fibMap p ι) := by
  rw [fibMap_eq]; infer_instance
end LateralTheory.E.FiberCover
