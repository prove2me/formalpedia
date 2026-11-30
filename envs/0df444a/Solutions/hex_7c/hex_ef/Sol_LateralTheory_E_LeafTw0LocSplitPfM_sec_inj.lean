-- Prove2me | solution 1 for LateralTheory.E.LeafTw0LocSplitPfM.sec_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:02:25.500824+00:00
-- url     : https://prove2.me/submissions/72712743-cf46-4090-b3a4-2d3402599284

import Definitions.hex_d8.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0LocSplitOf
import Definitions.hex_06.hex_c7.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0GenFreeOf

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0LocSplitPfM
namespace LateralTheory.E.LeafTw0LocSplitPfM
theorem _root_.solution {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) [Mono φ] (U : Scheme.{0}) :
    Function.Injective (fun x : Sec F U => Sec.map φ x) := by
  have h1 : Mono ((sheafToPresheaf _ _).map φ) := inferInstance
  have h2 : Mono (((sheafToPresheaf _ _).map φ).app (op U)) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 h2
end LateralTheory.E.LeafTw0LocSplitPfM
