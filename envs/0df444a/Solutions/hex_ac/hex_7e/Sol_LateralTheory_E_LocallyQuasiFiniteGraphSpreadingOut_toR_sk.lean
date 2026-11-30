-- Prove2me | solution 1 for LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut.toR_sk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:12:24.499755+00:00
-- url     : https://prove2.me/submissions/e88a84fe-11c1-48fd-833c-0ec6162b8346

import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
import Definitions.hex_b6.hex_4a.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadLQFGraphOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
open LateralTheory LateralTheory.E LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut
namespace LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut
theorem _root_.solution {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (R : Subalgebra k Ω) :
    toR R ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
  rw [← Spec.map_comp]; rfl
end LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut
