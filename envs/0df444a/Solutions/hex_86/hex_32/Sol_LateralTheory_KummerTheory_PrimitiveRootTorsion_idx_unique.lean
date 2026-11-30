-- Prove2me | solution 1 for LateralTheory.KummerTheory.PrimitiveRootTorsion.idx_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:48:51.28074+00:00
-- url     : https://prove2.me/submissions/b1401b9c-3472-4eba-9cdc-016406e0e106

import Definitions.hex_b5.hex_78.Def_Development_EtaleCohomology_KummerTheory_TwSecPf
import Definitions.hex_4b.hex_e7.Def_Development_EtaleCohomology_KummerTheory_PrimTorsPf
import Theorems.hex_e7.hex_5c.Thm_LateralTheory_KummerTheory_PrimitiveRootTorsion_prim_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsLocalRing GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.PrimitiveRootTorsion
variable {q : ℕ} [NeZero q] {B : Type} [CommRing B] [IsLocalRing B]
namespace LateralTheory.KummerTheory.PrimitiveRootTorsion
theorem _root_.solution (hq : IsUnit (q : B)) (ζ : Prim q B) {a b : (ZMod q)ˣ}
    (h : ζ.1 ^ (a : ZMod q).val = ζ.1 ^ (b : ZMod q).val) : a = b := by
  have h' := congrArg (residue B) h
  rw [map_pow, map_pow] at h'
  exact Units.ext (ZMod.val_injective q ((prim_res hq ζ).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h'))
end LateralTheory.KummerTheory.PrimitiveRootTorsion
