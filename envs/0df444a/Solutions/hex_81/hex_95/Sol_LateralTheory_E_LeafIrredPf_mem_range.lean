-- Prove2me | solution 1 for LateralTheory.E.LeafIrredPf.mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:52:37.99615+00:00
-- url     : https://prove2.me/submissions/335566b0-4016-44ad-b58c-cf01723863ab

import Definitions.hex_23.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendVCut
import Definitions.hex_8d.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_LeafIrredPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
open LateralTheory LateralTheory.E LateralTheory.E.LeafIrredPf
namespace LateralTheory.E.LeafIrredPf
theorem _root_.solution {C0 D0 S T : Scheme.{0}} {v0 : C0 ⟶ D0} {c0 : C0 ⟶ T} {q : D0 ⟶ S} {t : T ⟶ S}
    (h : IsPullback v0 c0 q t) (x : D0) (y : T) (hxy : q x = t y) : x ∈ Set.range v0 := by
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := t) x y hxy
  refine ⟨h.isoPullback.inv z, ?_⟩
  rw [← hz, ← h.isoPullback_inv_fst]
  rfl
end LateralTheory.E.LeafIrredPf
