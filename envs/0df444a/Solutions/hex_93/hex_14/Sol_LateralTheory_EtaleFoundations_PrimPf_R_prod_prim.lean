-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.PrimPf.R_prod_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:48:27.076528+00:00
-- url     : https://prove2.me/submissions/f0a3d8a9-82b7-4e38-a4a6-fa3aaca21c50

import Definitions.hex_60.hex_f6.Def_Development_EtaleCohomology_TateTwists_PrimitiveRootsOfUnityBasicIdentities
import Definitions.hex_e4.hex_5e.Def_Development_EtaleCohomology_TateTwists_CyclotomicPrimitiveRootProductIdentitiesOfAdjoin
import Theorems.hex_03.hex_5f.Thm_P2M_LateralTheory_EtaleFoundations_PrimPf___inj_b66e691eb37e
import Theorems.hex_f7.hex_a0.Thm_LateralTheory_EtaleFoundations_PrimPf_C_prod_prim
import Theorems.hex_20.hex_eb.Thm_P2M_LateralTheory_EtaleFoundations_PrimPf_map__C_prod_ea8cb2ea4f58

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
theorem _root_.solution (q : ℕ) [NeZero q] :
    ∏ a ∈ (range q).filter (fun a => Nat.Coprime a q), (X - C (θ q ^ a))
      = (cyclotomic q ℤ).map (algebraMap ℤ (R q)) := by
  apply Polynomial.map_injective _ (φ_inj q)
  rw [mapφ_C_prod, C_prod_prim, Polynomial.map_map, ← map_cyclotomic_int]
  congr 1; exact RingHom.ext_int _ _
end LateralTheory.EtaleFoundations.PrimPf
