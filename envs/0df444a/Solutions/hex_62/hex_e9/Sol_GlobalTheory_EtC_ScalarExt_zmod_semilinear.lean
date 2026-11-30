-- Prove2me | solution 1 for GlobalTheory.EtC.ScalarExt.zmod_semilinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:18:30.316134+00:00
-- url     : https://prove2.me/submissions/a126a27c-c749-4638-9bc5-c4d85ee6ffe5

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_06.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodSemilinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ScalarExt
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable {φ}
namespace GlobalTheory.EtC.ScalarExt
theorem _root_.solution {Q q : ℕ} [NeZero Q] (h : q ∣ Q) {I : Cx (ZMod Q)} {J : Cx (ZMod q)} (σ : SemiMap I J)
    (U : Scheme.{0}) (s : ℤ) (r : ULift.{1} (ZMod Q)) (a : Sec (I.X s) U) :
    σ.app U s (r • a) = liftHom (ZMod.castHom h (ZMod q)) r • σ.app U s a := by
  have hr : r = ((r.down.val : ℕ) : ULift.{1} (ZMod Q)) := ULift.ext _ _ (by
    first
    | rw [ULift.natCast_down, ZMod.natCast_zmod_val]
    | rw [ULift.down_natCast, ZMod.natCast_zmod_val])
  rw [hr, map_natCast, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]
end GlobalTheory.EtC.ScalarExt
