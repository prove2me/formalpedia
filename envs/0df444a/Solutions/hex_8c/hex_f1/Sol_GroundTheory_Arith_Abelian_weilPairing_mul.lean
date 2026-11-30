-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.weilPairing_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:35:49.879188+00:00
-- url     : https://prove2.me/submissions/bcb602c7-59e5-4f21-9ab5-27077183f0c2

import Mathlib
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Theorems.hex_41.hex_80.Thm_GroundTheory_Arith_Abelian_mulPullback_congr
import Theorems.hex_fc.hex_ce.Thm_GroundTheory_Arith_Abelian_mulPullback_algebraMap
import Theorems.hex_57.hex_e9.Thm_GroundTheory_Arith_Abelian_mulPullback_mul
import Theorems.hex_1c.hex_e7.Thm_GroundTheory_Arith_Abelian_mulPullback_ne_zero
import Theorems.hex_35.hex_54.Thm_GroundTheory_Arith_Abelian_translate_comp_mulPullback
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some



set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine AddSubgroup
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
local notation "ι" => algebraMap F W.toAffine.FunctionField
variable {W}
variable (W)
variable {W}
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {m n : ℕ} (hmn : ((m * n : ℕ) : F) ≠ 0) {S T : W.toAffine.Point}
    (hS : (m * n) • S = 0) (hT : n • T = 0) :
    weilPairing W (m * n) S T = weilPairing W n (m • S) T := by
  have hm : (m : F) ≠ 0 := fun h => hmn (by rw [Nat.cast_mul, h, zero_mul])
  have hn : (n : F) ≠ 0 := fun h => hmn (by rw [Nat.cast_mul, h, mul_zero])
  have hm0 : (m : ℤ) ≠ 0 := by
    have : m ≠ 0 := by rintro rfl; simp at hm
    exact_mod_cast this
  obtain ⟨f, g, h⟩ := exists_isWeilData W hn hT
  obtain ⟨hf, hg, hdiv, hn0, hpull⟩ := h
  have hmn0 : ((m * n : ℕ) : ℤ) ≠ 0 := by push_cast; exact mul_ne_zero hm0 hn0
  have hmS : n • (m • S) = 0 := by rw [smul_smul, mul_comm]; exact hS
  have hdata : IsWeilData W (m * n) T (f ^ m) (mulPullback W m hm0 g) := by
    refine ⟨pow_ne_zero m hf, mulPullback_ne_zero W hm0 hg, ?_, hmn0, ?_⟩
    · rw [divisorOf_pow W hf, hdiv, ← natCast_zsmul, smul_smul]
      push_cast
      ring_nf
    · rw [mulPullback_congr W (by push_cast; ring) hmn0 (mul_ne_zero hm0 hn0), mulPullback_mul W hm0 hn0,
        AlgHom.comp_apply, map_pow, hpull, ← map_pow, ← pow_mul, mul_comm n m]
  apply weilPairing_eq_of_translate_eq hS hdata
  have := DFunLike.congr_fun (translate_comp_mulPullback W hm0 S) g
  simp only [AlgHom.comp_apply] at this
  rw [this, natCast_zsmul, translate_eq_weilPairing_mul hmS ⟨hf, hg, hdiv, hn0, hpull⟩, map_mul,
    mulPullback_algebraMap]
end GroundTheory.Arith.Abelian
