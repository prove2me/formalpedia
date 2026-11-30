-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.isSupersingular_iff_card_torsionBy_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:26:31.779018+00:00
-- url     : https://prove2.me/submissions/17e7a4e0-43e4-4301-aec3-ef30b665774f

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Theorems.hex_bb.hex_4a.Thm_GroundTheory_Arith_Abelian_finite_torsionBy_natCast
import Theorems.hex_47.hex_4d.Thm_GroundTheory_Arith_Abelian_isSupersingular_iff_torsionBy_eq_bot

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
omit [CharP F p]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution :
    IsSupersingular E p ↔ Nat.card (AddSubgroup.torsionBy E.toAffine.Point (p : ℤ)) = 1 := by
  rw [isSupersingular_iff_torsionBy_eq_bot]
  constructor
  · intro h; rw [h]; exact AddSubgroup.card_bot
  · intro h
    have := finite_torsionBy_natCast E hp.out.ne_zero
    exact (AddSubgroup.eq_bot_iff_card _).mpr h
end GroundTheory.Arith.Abelian
