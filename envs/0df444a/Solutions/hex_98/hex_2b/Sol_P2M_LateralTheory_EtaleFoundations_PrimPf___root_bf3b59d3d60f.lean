-- Prove2me | solution 1 for P2M_LateralTheory_EtaleFoundations_PrimPf___root_bf3b59d3d60f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:17.876141+00:00
-- url     : https://prove2.me/submissions/3cc7c92a-e5ae-4d60-80fb-8fbfa94816e0

import Definitions.hex_60.hex_f6.Def_Development_EtaleCohomology_TateTwists_PrimitiveRootsOfUnityBasicIdentities
import Definitions.hex_e4.hex_5e.Def_Development_EtaleCohomology_TateTwists_CyclotomicPrimitiveRootProductIdentitiesOfAdjoin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Finset GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.PrimPf
namespace LateralTheory.EtaleFoundations.PrimPf
theorem _root_.solution (q : ℕ) [NeZero q] : φ q (θ q) = μ q := AdjoinRoot.lift_root _
end LateralTheory.EtaleFoundations.PrimPf
