-- Prove2me | solution 1 for P2M_LateralTheory_E_LeafTw0LocSplitPfM_iso_inv_mono__1f9b1c4bda4e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:02:12.461304+00:00
-- url     : https://prove2.me/submissions/e222fb75-fa4d-4f31-ab2b-504f50cc18be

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
theorem _root_.solution {C : Type*} [Category C] {X Y : C} (e : X ≅ Y) : Mono e.inv := inferInstance
end LateralTheory.E.LeafTw0LocSplitPfM
