-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.isSupersingular_iff_insepDeg_mulIsogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:33:20.978314+00:00
-- url     : https://prove2.me/submissions/2581d610-b4bc-4a9e-aa46-e97e00b4c4e0

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Theorems.hex_92.hex_87.Thm_GroundTheory_Arith_Abelian_isSupersingular_iff_card_ker_mulIsogeny
import Theorems.hex_aa.hex_cc.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_eq_insepDeg_mul
import Theorems.hex_ba.hex_11.Thm_GroundTheory_Arith_Abelian_degree_mulIsogeny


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
theorem _root_.solution (hn : (p : ℤ) ≠ 0) :
    IsSupersingular E p ↔ (mulIsogeny E p hn).insepDeg = p ^ 2 := by
  have hd := (mulIsogeny E p hn).degree_eq_insepDeg_mul
  rw [degree_mulIsogeny, Int.natAbs_natCast] at hd
  rw [isSupersingular_iff_card_ker_mulIsogeny E p hn]
  have hp2 : 0 < p ^ 2 := pow_pos hp.out.pos 2
  constructor
  · intro h; rw [h, mul_one] at hd; exact hd.symm
  · intro h
    rw [h] at hd
    exact (Nat.mul_eq_left hp2.ne').mp hd.symm
end GroundTheory.Arith.Abelian
