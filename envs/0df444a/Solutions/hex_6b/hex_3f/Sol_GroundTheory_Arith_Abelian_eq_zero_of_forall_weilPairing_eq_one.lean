-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.eq_zero_of_forall_weilPairing_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:02:33.702208+00:00
-- url     : https://prove2.me/submissions/2e488694-f3d6-41a4-ba3d-53c053b5af75

import Mathlib
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Theorems.hex_a6.hex_05.Thm_GroundTheory_Arith_Abelian_exists_mulPullback_eq_of_forall_translate_eq
import Theorems.hex_22.hex_44.Thm_GroundTheory_Arith_Abelian_mulPullback_injective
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
theorem _root_.solution {n : ℕ} (hn : (n : F) ≠ 0) {T : W.toAffine.Point}
    (hT : n • T = 0) (h : ∀ S : W.toAffine.Point, n • S = 0 → weilPairing W n S T = 1) : T = 0 := by
  obtain ⟨f, g, hd⟩ := exists_isWeilData W hn hT
  obtain ⟨hf, hg, hdiv, hn0, hpull⟩ := hd
  have hnF : ((n : ℤ) : F) ≠ 0 := by exact_mod_cast hn
  have hinv : ∀ S : W.toAffine.Point, (n : ℤ) • S = 0 → translate W S g = g := by
    intro S hS
    rw [natCast_zsmul] at hS
    rw [translate_eq_weilPairing_mul hS ⟨hf, hg, hdiv, hn0, hpull⟩, h S hS, map_one, one_mul]
  obtain ⟨k, hk⟩ := exists_mulPullback_eq_of_forall_translate_eq W hnF hn0 hinv
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [map_zero] at hk
    exact hg hk.symm
  have hkf : k ^ n = f := by
    apply mulPullback_injective W hn0
    rw [map_pow, hk, hpull]
  have hdk : (n : ℤ) • divisorOf W k = (n : ℤ) • (Finsupp.single T 1 - Finsupp.single 0 1) := by
    rw [natCast_zsmul, ← divisorOf_pow W hk0, hkf, hdiv, natCast_zsmul]
  have hdk' := smul_right_injective (CurveDivisor W) hn0 hdk
  have hsum := divisorSum_divisorOf W hk0
  rw [hdk'] at hsum
  simpa using hsum
end GroundTheory.Arith.Abelian
