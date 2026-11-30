-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.IsOrdinary.card_torsionBy_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:58:46.634573+00:00
-- url     : https://prove2.me/submissions/d93771a2-b081-4e48-918d-077f2f74025f

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Theorems.hex_85.hex_36.Thm_GroundTheory_Arith_Abelian_IsOrdinary_card_torsionBy_prime
import Theorems.hex_61.hex_16.Thm_GroundTheory_Arith_Abelian_card_torsionBy_pow_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] (E : WeierstrassCurve F)
  [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
namespace GroundTheory.Arith.Abelian
namespace IsOrdinary
theorem _root_.solution (h : IsOrdinary E p) (r : ℕ) :
    Nat.card (AddSubgroup.torsionBy E.toAffine.Point ((p ^ r : ℕ) : ℤ)) = p ^ r := by
  induction r with
  | zero =>
    have : AddSubgroup.torsionBy E.toAffine.Point ((p ^ 0 : ℕ) : ℤ) = ⊥ := by
      rw [eq_bot_iff]
      intro P hP
      rw [mem_torsionBy_natCast_iff, pow_zero, one_smul] at hP
      exact (AddSubgroup.mem_bot).mpr hP
    rw [this, AddSubgroup.card_bot, pow_zero]
  | succ r ih => rw [card_torsionBy_pow_succ, ih, h.card_torsionBy_prime, pow_succ, mul_comm]
end IsOrdinary
end GroundTheory.Arith.Abelian
