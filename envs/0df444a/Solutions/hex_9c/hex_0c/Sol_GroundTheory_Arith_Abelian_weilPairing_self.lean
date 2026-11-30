-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.weilPairing_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:28:13.44413+00:00
-- url     : https://prove2.me/submissions/24e31dec-a0a3-4734-803c-9622257cf8d1

import Mathlib
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Theorems.hex_84.hex_77.Thm_GroundTheory_Arith_Abelian_divisorOf_prod
import Theorems.hex_4f.hex_34.Thm_GroundTheory_Arith_Abelian_sum_range_add_zsmul_shift
import Theorems.hex_9e.hex_2f.Thm_GroundTheory_Arith_Abelian_divisorOf_translate_apply
import Theorems.hex_a8.hex_e6.Thm_GroundTheory_Arith_Abelian_exists_algebraMap_eq_of_divisorOf_eq_zero
import Theorems.hex_da.hex_a0.Thm_GroundTheory_Arith_Abelian_exists_algebraMap_eq_of_pow_eq
import Theorems.hex_1f.hex_15.Thm_GroundTheory_Arith_Abelian_exists_zsmul_eq
import Theorems.hex_fc.hex_ce.Thm_GroundTheory_Arith_Abelian_mulPullback_algebraMap
import Theorems.hex_58.hex_40.Thm_GroundTheory_Arith_Abelian_translate_algebraMap
import Theorems.hex_35.hex_54.Thm_GroundTheory_Arith_Abelian_translate_comp_mulPullback
import Theorems.hex_a7.hex_dc.Thm_GroundTheory_Arith_Abelian_translate_ne_zero
import Theorems.hex_f5.hex_3b.Thm_GroundTheory_Arith_Abelian_translate_translate
import Theorems.hex_5c.hex_b5.Thm_GroundTheory_Arith_Abelian_translate_zero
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
theorem _root_.solution {n : ℕ} (hn : (n : F) ≠ 0) {T : W.toAffine.Point} (hT : n • T = 0) :
    weilPairing W n T T = 1 := by
  classical
  obtain ⟨f, g, h⟩ := exists_isWeilData W hn hT
  obtain ⟨hf, hg, hdiv, hn0, hpull⟩ := h
  have hn' : n ≠ 0 := by exact_mod_cast hn0
  have hT' : (n : ℤ) • T = 0 := by rw [natCast_zsmul]; exact hT
  obtain ⟨T'', hT''⟩ := exists_zsmul_eq W hn0 T

  set H := ∏ i ∈ Finset.range n, translate W ((i : ℤ) • T) f with hH
  have hH0 : ∀ i ∈ Finset.range n, translate W ((i : ℤ) • T) f ≠ 0 :=
    fun i _ => translate_ne_zero W _ hf
  set χ : W.toAffine.Point → ℤ := fun Q => if (0 : W.toAffine.Point) = Q then 1 else 0 with hχ
  have hdivH : divisorOf W H = 0 := by
    ext P
    rw [hH, divisorOf_prod W _ _ hH0, Finsupp.finsetSum_apply, Finsupp.zero_apply]
    have key : ∀ i : ℕ, divisorOf W (translate W ((i : ℤ) • T) f) P =
        n * (χ (P - T + (i : ℤ) • T) - χ (P - T + T + (i : ℤ) • T)) := by
      intro i
      have c1 : (T = P + (i : ℤ) • T) ↔ ((0 : W.toAffine.Point) = P - T + (i : ℤ) • T) := by
        rw [show P - T + (i : ℤ) • T = P + (i : ℤ) • T - T by abel,
          eq_comm (a := (0 : W.toAffine.Point)), sub_eq_zero, eq_comm]
      rw [divisorOf_translate_apply W _ hf, hdiv, Finsupp.smul_apply, Finsupp.sub_apply,
        Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul, sub_add_cancel, hχ]
      simp only [c1]
    simp only [key]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_range_add_zsmul_shift χ hT (P - T), sub_self,
      mul_zero]
  have hHne : H ≠ 0 := Finset.prod_ne_zero_iff.mpr hH0
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_divisorOf_eq_zero W hHne hdivH

  set ψ : ℕ → W.toAffine.FunctionField := fun i => translate W ((i : ℤ) • T'') g with hψ
  set G := ∏ i ∈ Finset.range n, ψ i with hG
  have hstep : ∀ i : ℕ, (ψ i) ^ n = mulPullback W n hn0 (translate W ((i : ℤ) • T) f) := by
    intro i
    rw [hψ]
    dsimp only
    rw [← map_pow, ← hpull]
    have := DFunLike.congr_fun (translate_comp_mulPullback W hn0 ((i : ℤ) • T'')) f
    simp only [AlgHom.comp_apply] at this
    rw [this, smul_comm, hT'']
  have hGn : G ^ n = ι c := by
    rw [hG, ← Finset.prod_pow, Finset.prod_congr rfl fun i _ => hstep i, ← map_prod, ← hH, ← hc,
      mulPullback_algebraMap]
  obtain ⟨d, hd⟩ := exists_algebraMap_eq_of_pow_eq W hn' hGn
  have hshift : translate W T'' G = ∏ i ∈ Finset.range n, ψ (i + 1) := by
    rw [hG, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hψ]
    dsimp only
    rw [translate_translate]
    congr 1
    push_cast
    rw [add_zsmul, one_zsmul, add_comm]
  have hfix : translate W T'' G = G := by rw [← hd, translate_algebraMap]
  have h1 := Finset.prod_range_succ' ψ n
  have h2 := Finset.prod_range_succ ψ n
  rw [← hshift, hfix] at h1
  rw [← hG] at h2
  have hGne : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => translate_ne_zero W _ hg
  have hψn : ψ n = ψ 0 := mul_left_cancel₀ hGne (h2.symm.trans h1)
  have hgT : translate W T g = ι 1 * g := by
    have : ψ n = translate W T g := by rw [hψ]; dsimp only; rw [hT'']
    rw [← this, hψn, hψ]
    dsimp only
    rw [Nat.cast_zero, zero_smul, translate_zero, map_one, one_mul, AlgHom.id_apply]
  exact weilPairing_eq_of_translate_eq hT ⟨hf, hg, hdiv, hn0, hpull⟩ hgT
end GroundTheory.Arith.Abelian
