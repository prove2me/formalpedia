-- Prove2me | solution 1 for P2M_LateralTheory_EtaleFoundations_PrimPf___pow_59f5732023a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:32:29.444591+00:00
-- url     : https://prove2.me/submissions/20619d06-8397-43dd-b0b9-9e2eb1a86d6c

import Definitions.hex_60.hex_f6.Def_Development_EtaleCohomology_TateTwists_PrimitiveRootsOfUnityBasicIdentities
import Definitions.hex_e4.hex_5e.Def_Development_EtaleCohomology_TateTwists_CyclotomicPrimitiveRootProductIdentitiesOfAdjoin
import Theorems.hex_98.hex_2b.Thm_P2M_LateralTheory_EtaleFoundations_PrimPf___root_bf3b59d3d60f
import Theorems.hex_03.hex_5f.Thm_P2M_LateralTheory_EtaleFoundations_PrimPf___inj_b66e691eb37e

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
theorem _root_.solution (q : ℕ) [NeZero q] : θ q ^ q = 1 :=
  φ_inj q (by rw [map_pow, φ_root, map_one, (hμ q).pow_eq_one])
end LateralTheory.EtaleFoundations.PrimPf
