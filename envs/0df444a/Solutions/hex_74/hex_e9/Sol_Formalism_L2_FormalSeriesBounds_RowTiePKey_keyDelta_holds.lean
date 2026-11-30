-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKey.keyDelta_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:54:55.690985+00:00
-- url     : https://prove2.me/submissions/05d4bb10-aa9e-45bd-9e4c-88e8a8aa61c5

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_ef.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDelta
import Theorems.hex_00.hex_21.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_mm_exists
import Theorems.hex_c6.hex_a3.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_mm_of_ge
import Theorems.hex_5e.hex_bc.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_mm_add
import Theorems.hex_08.hex_4b.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_mm_neg
import Theorems.hex_67.hex_27.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_v_unit
import Theorems.hex_90.hex_54.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_pow_lk_close
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.L2.FormalSeriesBounds
namespace RowTiePKey
open RowTiePE0
section Val
variable {C : Type} [Field C] {V : VF C}
private lemma ge_zero_pow_of_ge_zero {s : C} (hs : V.Ge 0 s) (n : ℕ) : V.Ge 0 (s ^ n) := by
  unfold VF.Ge at hs ⊢
  rw [AddValuation.map_pow]
  have h0 : (0 : WithTop ℝ) ≤ V.v s := by simpa using hs
  simpa using nsmul_nonneg h0 n
end Val
section Main
private lemma mm_pow_l_pow_sub_of_mm_sub {C : Type} [Field C] {V : VF C} {s t : C} (hs : V.Ge 0 s) (ht : V.Ge 0 t)
    (h : V.MM (s - t)) (k : ℕ) : V.MM (s ^ V.l ^ k - t ^ V.l ^ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, pow_one]
    exact h
  · obtain ⟨r, hr, hge⟩ := mm_exists h
    exact mm_of_ge (add_pos_of_pos_of_nonneg hr (le_min zero_le_one hr.le))
      (pow_lk_close hs ht hr.le hge k hk)
private lemma mm_em_add_sub_em_pow_l_pow {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} [NeZero d]
    (K : KeyData C V O n d) (a : ZMod d) (y : O) (k : ℕ) :
    V.MM ((K.em (a + k)) y - (K.em a) y ^ V.l ^ k) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, pow_zero, pow_one, sub_self]
    unfold VF.MM
    rw [AddValuation.map_zero]
    simp
  | succ k ih =>
    have h1 := K.6 (a + k) y
    have h2 := mm_pow_l_pow_sub_of_mm_sub (K.5 (a + k) y) (ge_zero_pow_of_ge_zero (K.5 a y) _) ih 1
    simp only [pow_one] at h2
    have h3 := mm_add h1 h2
    rw [sub_add_sub_cancel] at h3
    rw [Nat.cast_succ, ← add_assoc, pow_succ, pow_mul]
    exact h3
end Main
end RowTiePKey
end Formalism.L2.FormalSeriesBounds
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKey
open RowTiePE0
namespace Formalism.L2.FormalSeriesBounds.RowTiePKey
theorem _root_.solution : KeyDeltaSt := by
  intro C _ _ V O _ n d _ K χ c hχ hcong
  have hunit : V.v (χ K.7) = 0 := by
    apply v_unit
    have h := mm_add (hcong K.7) (K.9 c)
    rwa [sub_add_sub_cancel] at h
  have hunit' : V.v ((K.em c) K.7) = 0 := v_unit (K.9 c)
  have hrad : ∀ x : O, (∀ a, V.MM ((K.em a) x)) → ∀ r : ℝ, (∀ w, V.Ge r (χ w - (K.em c) w)) →
      V.Ge (r + 1) (χ x - (K.em c) x) := by
    intro x hx r hr
    obtain ⟨w, hw⟩ := K.10 x hx
    have hχw : χ K.7 * χ x = (V.l : C) * χ w := by rw [← map_mul, hw, map_mul, map_natCast]
    have hew : (K.em c) K.7 * (K.em c) x = (V.l : C) * (K.em c) w := by
      rw [← map_mul, hw, map_mul, map_natCast]
    have hid : χ K.7 * (χ x - (K.em c) x)
        = (V.l : C) * (χ w - (K.em c) w) + -((χ K.7 - (K.em c) K.7) * (K.em c) x) := by
      linear_combination hχw - hew
    have hex : (1 : WithTop ℝ) ≤ V.v ((K.em c) x) := by
      have h := congrArg V.v hew
      rw [AddValuation.map_mul, AddValuation.map_mul, hunit', zero_add, V.4] at h
      rw [h]
      have h0 := K.5 c w
      unfold VF.Ge at h0
      calc (1 : WithTop ℝ) = 1 + 0 := (add_zero 1).symm
        _ ≤ 1 + V.v ((K.em c) w) := add_le_add le_rfl (show (0 : WithTop ℝ) ≤ V.v ((K.em c) w) by simpa using h0)
    have hv : V.v (χ x - (K.em c) x) = V.v (χ K.7 * (χ x - (K.em c) x)) := by
      rw [AddValuation.map_mul, hunit, zero_add]
    unfold VF.Ge
    rw [hv, hid]
    refine le_trans (le_min ?_ ?_) (AddValuation.map_add _ _ _)
    · rw [AddValuation.map_mul, V.4, WithTop.coe_add, WithTop.coe_one, add_comm (1 : WithTop ℝ)]
      exact add_le_add (show (r : WithTop ℝ) ≤ _ from hr w) le_rfl
    · rw [AddValuation.map_neg, AddValuation.map_mul, WithTop.coe_add, WithTop.coe_one]
      exact add_le_add (show (r : WithTop ℝ) ≤ _ from hr K.7) hex
  have hradY : ∀ y : O, ∀ a, V.MM ((K.em a) (y ^ V.l ^ d - y)) := by
    intro y a
    have h := mm_em_add_sub_em_pow_l_pow K a y d
    rw [ZMod.natCast_self, add_zero] at h
    rw [map_sub, map_pow]
    have h' := mm_neg h
    rwa [neg_sub] at h'
  have step : ∀ r : ℝ, (∀ w, V.Ge r (χ w - (K.em c) w)) → ∀ y, V.Ge (r + 1) (χ y - (K.em c) y) := by
    intro r hr y
    have hx := hrad _ (hradY y) r hr
    have hpow : ∀ ρ : ℝ, 0 < ρ → V.Ge ρ (χ y - (K.em c) y) →
        V.Ge (ρ + min 1 ρ) (χ (y ^ V.l ^ d) - (K.em c) (y ^ V.l ^ d)) := by
      intro ρ hρ hge
      rw [map_pow, map_pow]
      exact pow_lk_close (hχ y) (K.5 c y) hρ.le hge d (Nat.pos_of_ne_zero (NeZero.ne d))
    have hdec : χ y - (K.em c) y = (χ (y ^ V.l ^ d) - (K.em c) (y ^ V.l ^ d))
        + -(χ (y ^ V.l ^ d - y) - (K.em c) (y ^ V.l ^ d - y)) := by
      simp only [map_sub]
      ring
    unfold VF.Ge
    cases hv : V.v (χ y - (K.em c) y) with
    | top => exact le_top
    | coe ρ =>
      have hρ : 0 < ρ := by
        have h := hcong y
        unfold VF.MM at h
        rw [hv] at h
        exact_mod_cast h
      have hge : V.Ge ρ (χ y - (K.em c) y) := by
        unfold VF.Ge
        rw [hv]
      have h1 := hpow ρ hρ hge
      unfold VF.Ge at h1 hx
      have h2 : min ((ρ + min 1 ρ : ℝ) : WithTop ℝ) ((r + 1 : ℝ) : WithTop ℝ) ≤ (ρ : WithTop ℝ) := by
        rw [← hv, hdec]
        refine le_trans (min_le_min h1 ?_) (AddValuation.map_add _ _ _)
        rw [AddValuation.map_neg]
        exact hx
      rw [← WithTop.coe_min, WithTop.coe_le_coe] at h2
      rw [WithTop.coe_le_coe]
      rcases le_total (r + 1) (ρ + min 1 ρ) with hle | hle
      · rw [min_eq_right hle] at h2
        exact h2
      · rw [min_eq_left hle] at h2
        have : 0 < min 1 ρ := lt_min one_pos hρ
        linarith
  have all : ∀ N : ℕ, ∀ y, V.Ge N (χ y - (K.em c) y) := by
    intro N
    induction N with
    | zero =>
      intro y
      rw [Nat.cast_zero]
      have h0 := hχ y
      have h1 := K.5 c y
      unfold VF.Ge at h0 h1 ⊢
      rw [sub_eq_add_neg]
      refine le_trans (le_min h0 ?_) (AddValuation.map_add _ _ _)
      rw [AddValuation.map_neg]
      exact h1
    | succ N ih =>
      intro y
      rw [Nat.cast_succ]
      exact step N ih y
  intro y
  have htop : V.v (χ y - (K.em c) y) = ⊤ := by
    cases hv : V.v (χ y - (K.em c) y) with
    | top => rfl
    | coe ρ =>
      exfalso
      obtain ⟨N, hN⟩ := exists_nat_gt ρ
      have h := all N y
      unfold VF.Ge at h
      rw [hv, WithTop.coe_le_coe] at h
      linarith
  rw [AddValuation.top_iff] at htop
  exact sub_eq_zero.mp htop
end Formalism.L2.FormalSeriesBounds.RowTiePKey
