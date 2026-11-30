-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.IsOrdinary.nonempty_torsionBy_pow_addEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:08:28.501828+00:00
-- url     : https://prove2.me/submissions/4e9c52b7-3bf8-44df-9f4f-45c8a4e41462

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Theorems.hex_bb.hex_4a.Thm_GroundTheory_Arith_Abelian_finite_torsionBy_natCast
import Theorems.hex_67.hex_c7.Thm_GroundTheory_Arith_Abelian_IsOrdinary_card_torsionBy_pow
import Theorems.hex_39.hex_53.Thm_GroundTheory_Arith_Abelian_IsOrdinary_exists_addOrderOf_eq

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
    Nonempty (AddSubgroup.torsionBy E.toAffine.Point ((p ^ r : ℕ) : ℤ) ≃+ ZMod (p ^ r)) := by
  have := finite_torsionBy_natCast E (pow_ne_zero r hp.out.ne_zero)
  obtain ⟨Q, hQ, hord⟩ := h.exists_addOrderOf_eq E p r
  set G := AddSubgroup.torsionBy E.toAffine.Point ((p ^ r : ℕ) : ℤ)
  have hcard : Nat.card G = p ^ r := h.card_torsionBy_pow E p r
  let x : G := ⟨Q, (mem_torsionBy_natCast_iff E _ Q).mpr hQ⟩
  have hx : addOrderOf x = Nat.card G := by
    rw [hcard, ← hord]
    exact AddSubgroup.addOrderOf_mk Q _
  have hcyc : IsAddCyclic G := isAddCyclic_of_addOrderOf_eq_card x hx
  exact ⟨(zmodAddCyclicAddEquiv hcyc).symm.trans (ZMod.ringEquivCongr hcard).toAddEquiv⟩
end IsOrdinary
end GroundTheory.Arith.Abelian
