-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.valuationInfty_mulPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:30:31.491743+00:00
-- url     : https://prove2.me/submissions/60fb5a67-c819-419a-8dff-762294e1615d

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Theorems.hex_a3.hex_ce.Thm_GroundTheory_Arith_Abelian_mulPullback_genX
import Theorems.hex_0b.hex_16.Thm_GroundTheory_Arith_Abelian_aeval_genX
import Theorems.hex_dd.hex_bd.Thm_GroundTheory_Arith_Abelian_valuationInfty_algebraMap_const_eq_one
import Theorems.hex_93.hex_88.Thm_GroundTheory_Arith_Abelian_eq_valuationInfty_of_genX
import Theorems.hex_05.hex_99.Thm_GroundTheory_Arith_Abelian_valuationInfty_genX
import Theorems.hex_6c.hex_6e.Thm_GroundTheory_Arith_Abelian_valuation_poly_of_one_lt
import Theorems.hex_0a.hex_d0.Thm_P2M_GroundTheory_Arith_Abelian__Sq_ne_zero_of_ne_zero_fd3fba5d47fb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
variable [IsAlgClosed F]
omit [IsAlgClosed F] [DecidableEq F]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {n : ℤ} (hn : (n : F) ≠ 0) (hn0 : n ≠ 0)
    (f : W.toAffine.FunctionField) :
    valuationInfty W (mulPullback W n hn0 f) = valuationInfty W f := by
  let w := (valuationInfty W).comap (mulPullback W n hn0).toRingHom
  have hwapp : ∀ g, w g = valuationInfty W (mulPullback W n hn0 g) := fun g => rfl
  have hF : ∀ c : F, c ≠ 0 → w (algebraMap F W.toAffine.FunctionField c) = 1 := fun c hc => by
    rw [hwapp, AlgHom.commutes, valuationInfty_algebraMap_const_eq_one W hc]
  have hΦ0 : W.Φ n ≠ 0 := by
    intro h
    have := W.natDegree_Φ n
    rw [h, natDegree_zero] at this
    have : 0 < n.natAbs ^ 2 := by positivity
    omega
  have hΨ0 : W.ΨSq n ≠ 0 := ΨSq_ne_zero_of_ne_zero W hn0
  have hvF : ∀ c : F, c ≠ 0 → valuationInfty W (algebraMap F W.toAffine.FunctionField c) = 1 :=
    fun c hc => valuationInfty_algebraMap_const_eq_one W hc
  have hΦ := valuation_poly_of_one_lt (valuationInfty W) hvF two_pos (valuationInfty_genX W) hΦ0
  have hΨ := valuation_poly_of_one_lt (valuationInfty W) hvF two_pos (valuationInfty_genX W) hΨ0
  rw [W.natDegree_Φ n] at hΦ
  rw [W.natDegree_ΨSq hn] at hΨ
  have hx : w (genX W) = exp 2 := by
    rw [hwapp, mulPullback_genX, aeval_genX, aeval_genX, map_div₀, hΦ, hΨ, ← exp_sub]
    congr 1
    have h1 : 1 ≤ n.natAbs ^ 2 := Nat.one_le_pow _ _ (Int.natAbs_pos.mpr hn0)
    push_cast [Nat.cast_sub h1]
    ring
  exact DFunLike.congr_fun (eq_valuationInfty_of_genX w hF hx) f
end GroundTheory.Arith.Abelian
