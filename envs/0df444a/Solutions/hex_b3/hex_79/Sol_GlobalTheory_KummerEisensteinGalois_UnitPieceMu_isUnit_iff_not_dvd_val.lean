-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.UnitPieceMu.isUnit_iff_not_dvd_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:09:01.584352+00:00
-- url     : https://prove2.me/submissions/f865e401-8b28-4f8a-a590-78642dfebefe

import Mathlib
import Definitions.hex_cf.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DropConst
import Definitions.hex_8e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveCharacterEntrySumEisensteinProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPiece Finset
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPieceMu
variable {K : Type} [Field K] [CharZero K]
namespace GlobalTheory.KummerEisensteinGalois.UnitPieceMu
theorem _root_.solution (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (c : ZMod (p ^ m)) :
    IsUnit c ↔ ¬ p ∣ c.val := by
  have hp : p.Prime := Fact.out
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm, hp.coprime_iff_not_dvd]
end GlobalTheory.KummerEisensteinGalois.UnitPieceMu
