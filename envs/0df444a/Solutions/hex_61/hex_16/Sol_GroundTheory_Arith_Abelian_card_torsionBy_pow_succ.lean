-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.card_torsionBy_pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:15:33.580103+00:00
-- url     : https://prove2.me/submissions/20ef52c8-0e61-42f3-979b-c3563ce6f43e

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Theorems.hex_8e.hex_cc.Thm_GroundTheory_Arith_Abelian_torsionPowSucc_surjective
import Theorems.hex_0d.hex_4d.Thm_GroundTheory_Arith_Abelian_card_ker_torsionPowSucc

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
theorem _root_.solution (r : ℕ) :
    Nat.card (AddSubgroup.torsionBy E.toAffine.Point ((p ^ (r + 1) : ℕ) : ℤ)) =
      Nat.card (AddSubgroup.torsionBy E.toAffine.Point (p : ℤ)) *
        Nat.card (AddSubgroup.torsionBy E.toAffine.Point ((p ^ r : ℕ) : ℤ)) := by
  have h := (torsionPowSucc E p r).ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr (torsionPowSucc_surjective E p r),
    AddSubgroup.card_top, card_ker_torsionPowSucc] at h
  exact h.symm
end GroundTheory.Arith.Abelian
