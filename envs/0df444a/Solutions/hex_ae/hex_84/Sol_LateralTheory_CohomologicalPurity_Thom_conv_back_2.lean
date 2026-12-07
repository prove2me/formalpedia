-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.Thom.conv_back
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:33:58.996268+00:00
-- url     : https://prove2.me/submissions/ab36fa46-7907-4ed9-8924-34ca5e895631

import Definitions.hex_4b.hex_c5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBPf
import Definitions.hex_47.hex_77.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBMapPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
theorem solution {A : Type} [CommRing A] {N n : ℕ} (w : ComposableArrows (Vec N 0 (Spec (CommRingCat.of A))) n) :
    conv (back w) (fun _ => rfl) = w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
