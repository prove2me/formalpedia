-- Prove2me | solution 1 for LateralTheory.E.E8.TwSec.FieldZ.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:00:25.49868+00:00
-- url     : https://prove2.me/submissions/241743dc-1f98-4bb8-8705-411906724faf

import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut
import Definitions.hex_5a.hex_72.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwFieldZPf
import Theorems.hex_f1.hex_c4.Thm_LateralTheory_E_E8_TwSec_FieldZ_prim_isPrim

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
open LateralTheory LateralTheory.E LateralTheory.E.E8 LateralTheory.E.E8.TwSec LateralTheory.E.E8.TwSec.FieldZ
variable {q : ℕ} [NeZero q] {K : Type} [CommRing K] [IsDomain K]
namespace LateralTheory.E.E8.TwSec.FieldZ
theorem _root_.solution (ζ ξ : Prim q K) : ∃ u : (ZMod q)ˣ, ξ.1 = ζ.1 ^ (u : ZMod q).val := by
  obtain ⟨i, hi, h⟩ := (prim_isPrim ζ).eq_pow_of_pow_eq_one (prim_isPrim ξ).pow_eq_one
  have hc : i.Coprime q := ((prim_isPrim ζ).pow_iff_coprime (Nat.pos_of_ne_zero (NeZero.ne q)) i).1 (h ▸ prim_isPrim ξ)
  refine ⟨ZMod.unitOfCoprime i hc, ?_⟩
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hi, h]
end LateralTheory.E.E8.TwSec.FieldZ
