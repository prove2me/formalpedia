-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.cg_one_pow_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:25:21.604579+00:00
-- url     : https://prove2.me/submissions/2a7561ac-9bd2-4e58-a23a-4725936b51c4

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_cd.hex_66.Thm_Formalism_L2_FormalSeriesBounds_IndAr_ge_pow_mul
import Theorems.hex_a4.hex_79.Thm_P2M_Formalism_L2_FormalSeriesBounds_IndAr_ge_natCast__5da5da7ea3e1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
private theorem ge_add_lemma {w : ℝ} {a b : C} (ha : V.Ge w a) (hb : V.Ge w b) : V.Ge w (a + b) :=
  le_trans (le_min ha hb) (V.v.map_add a b)
private theorem ge_mul_lemma_2 {w w' : ℝ} {a b : C} (ha : V.Ge w a) (hb : V.Ge w' b) : V.Ge (w + w') (a * b) := by
  unfold VF.Ge at *
  rw [AddValuation.map_mul, WithTop.coe_add]
  exact add_le_add ha hb
private theorem ge_mono_lemma_3 {w w' : ℝ} {a : C} (ha : V.Ge w a) (h : w' ≤ w) : V.Ge w' a :=
  le_trans (WithTop.coe_le_coe.2 h) ha
private theorem ge_zero_lemma_6 (w : ℝ) : V.Ge w (0 : C) := by
  unfold VF.Ge
  rw [AddValuation.map_zero]
  exact le_top
private theorem ge_sum_lemma_7 {ι : Type} (s : Finset ι) {f : ι → C} {w : ℝ} (h : ∀ i ∈ s, V.Ge w (f i)) :
    V.Ge w (∑ i ∈ s, f i) := by
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty]
    exact ge_zero_lemma_6 w
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact ge_add_lemma (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
private theorem ge_l_lemma_9 : V.Ge 1 (V.l : C) := by
  unfold VF.Ge
  rw [V.v_l]
  simp
end IndAr
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
variable {O : Type} [CommRing O] {d : ℕ} [NeZero d]
end IndAr
namespace IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
end IndAr
namespace IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
end IndAr
end Formalism.L2.FormalSeriesBounds
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.IndAr
theorem _root_.solution {δ : ℝ} (hδ : 0 < δ) {e : C} (h : Cg V δ e 1) :
    Cg V (δ + min δ 1) (e ^ V.l) 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, e = t + 1 := ⟨e - 1, by ring⟩
  unfold Cg at *
  rw [add_sub_cancel_right] at h
  rw [add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  apply ge_sum_lemma_7
  intro m hm
  have hm' : m < V.l := Finset.mem_range.1 hm
  by_cases hml : m + 1 < V.l
  · obtain ⟨q, hq⟩ := V.l_prime.dvd_choose_self (Nat.succ_ne_zero m) hml
    rw [hq, Nat.cast_mul]
    have h1 : V.Ge ((m + 1 : ℕ) * δ) (t ^ (m + 1)) := ge_pow_mul h _
    have h2 : V.Ge 1 ((V.l : C) * (q : C)) := by
      have h3 := ge_mul_lemma_2 ge_l_lemma_9 (ge_natCast' (V := V) q)
      rwa [add_zero] at h3
    apply ge_mono_lemma_3 (ge_mul_lemma_2 h1 h2)
    have h4 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have h5 : min δ 1 ≤ 1 := min_le_right _ _
    nlinarith
  · have hml' : m + 1 = V.l := by omega
    rw [hml', Nat.choose_self, Nat.cast_one, mul_one]
    have h1 : V.Ge (V.l * δ) (t ^ V.l) := ge_pow_mul h _
    apply ge_mono_lemma_3 h1
    have h4 : (2 : ℝ) ≤ V.l := by exact_mod_cast V.l_prime.two_le
    have h5 : min δ 1 ≤ δ := min_le_left _ _
    nlinarith
end Formalism.L2.FormalSeriesBounds.IndAr
