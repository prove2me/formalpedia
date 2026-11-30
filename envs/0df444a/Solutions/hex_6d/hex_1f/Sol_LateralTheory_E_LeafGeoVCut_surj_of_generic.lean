-- Prove2me | solution 1 for LateralTheory.E.LeafGeoVCut.surj_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:37:39.082886+00:00
-- url     : https://prove2.me/submissions/4f12574c-d82b-497c-9f92-6c7c50b54775

import Definitions.hex_e8.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeoCut
import Definitions.hex_61.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeoVCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafGeoVCut
namespace LateralTheory.E.LeafGeoVCut
theorem _root_.solution {Y X : Scheme.{0}} [IrreducibleSpace X] (f : Y ⟶ X) [IsProper f]
    (hη : genericPoint X ∈ Set.range f) : Surjective f := by
  have hc : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
  have h1 : closure ({genericPoint X} : Set X) ⊆ Set.range f :=
    closure_minimal (Set.singleton_subset_iff.mpr hη) hc
  rw [(genericPoint_spec X).def] at h1
  exact ⟨fun x => h1 (Set.mem_univ x)⟩
end LateralTheory.E.LeafGeoVCut
