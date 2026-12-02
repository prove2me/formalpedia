-- Prove2me | solution 1 for HardCoreBochner.comparison_display
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:29:13.551427+00:00
-- url     : https://prove2.me/submissions/8398e8fb-5e6b-491c-9f95-07a8860097fd

import Definitions.hex_9f.hex_25.Def_HardCoreBochner_IsDownClosedLaw
import Definitions.hex_99.hex_87.Def_HardCoreBochner_gen
import Definitions.hex_2e.hex_cc.Def_HardCoreBochner_ip
import Definitions.hex_60.hex_1a.Def_HardCoreBochner_pinGen
import Definitions.hex_f4.hex_25.Def_mm_mcmc
import Definitions.hex_fa.hex_d0.Def_HardCoreBochner_dirP
import Definitions.hex_64.hex_9f.Def_HardCoreBochner_rmax
import Theorems.hex_4a.hex_18.Thm_HardCoreBochner_lemma_2_1

section
namespace HardCoreBochner.Dev.Base

open scoped BigOperators
open HardCoreBochner

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_split (v : V) (F : (V → Bool) → ℝ) :
    ∑ σ, F σ = ∑ σ, (if σ v = false then F σ + F (Function.update σ v true) else 0) := by
  have h1 : ∑ σ, F σ = ∑ σ, (if σ v = false then F σ else 0) + ∑ σ, (if σ v = false then 0 else F σ) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro σ _; split_ifs <;> simp
  have h2 : ∑ σ, (if σ v = false then (0:ℝ) else F σ) = ∑ σ, (if σ v = false then F (Function.update σ v true) else 0) := by
    have e : ∑ σ, (if σ v = false then (0:ℝ) else F σ) = ∑ σ, (if ¬ (σ v = false) then F σ else 0) := by
      apply Finset.sum_congr rfl; intro σ _; split_ifs <;> simp_all
    rw [e, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun σ _ => Function.update σ v false) (fun σ _ => Function.update σ v true) ?_ ?_ ?_ ?_ ?_
    · intro σ _; simp
    · intro σ _; simp
    · intro σ hσ; simp at hσ; funext w; by_cases hw : w = v
      · subst hw; simp [hσ]
      · simp [Function.update_of_ne hw]
    · intro σ hσ; simp at hσ; funext w; by_cases hw : w = v
      · subst hw; simp [hσ]
      · simp [Function.update_of_ne hw]
    · intro σ hσ; simp at hσ; congr 1; funext w; by_cases hw : w = v
      · subst hw; simp [hσ]
      · simp [Function.update_of_ne hw]
  rw [h1, h2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro σ _; split_ifs <;> simp

end HardCoreBochner.Dev.Base
end

section
namespace HardCoreBochner.Dev.Cmp

open scoped BigOperators
open Matrix
open HardCoreBochner HardCoreBochner.Dev.Base

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem filter_eq (σ : V → Bool) (v : V) :
    Finset.univ.filter (fun z : V → Bool => ∀ w : V, w ≠ v → z w = σ w) =
      {Function.update σ v true, Function.update σ v false} := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    cases hz : z v
    · right; funext w; by_cases hw : w = v
      · subst hw; simp [hz]
      · simp [Function.update_of_ne hw, h w hw]
    · left; funext w; by_cases hw : w = v
      · subst hw; simp [hz]
      · simp [Function.update_of_ne hw, h w hw]
  · rintro (h | h) w hw <;> simp [h, Function.update_of_ne hw]

theorem ne_tf (σ : V → Bool) (v : V) : Function.update σ v true ≠ Function.update σ v false := by
  intro h; have := congrFun h v; simp at this

theorem glauber_apply (μ : (V → Bool) → ℝ) (f : (V → Bool) → ℝ) (σ : V → Bool) :
    (MarkovMixing.glauber μ *ᵥ f) σ =
      (Fintype.card V : ℝ)⁻¹ * ∑ v : V,
        (μ (Function.update σ v true) * f (Function.update σ v true) +
          μ (Function.update σ v false) * f (Function.update σ v false)) /
        (μ (Function.update σ v true) + μ (Function.update σ v false)) := by
  simp only [Matrix.mulVec, dotProduct, MarkovMixing.glauber]
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  rw [filter_eq σ v, Finset.sum_pair (ne_tf σ v)]
  have : ∀ i : V → Bool, (if ∀ (w : V), w ≠ v → i w = σ w then μ i / (μ (Function.update σ v true) + μ (Function.update σ v false)) else 0) * f i =
      if ∀ (w : V), w ≠ v → i w = σ w then μ i * f i / (μ (Function.update σ v true) + μ (Function.update σ v false)) else 0 := by
    intro i; split_ifs <;> ring
  simp only [this]
  rw [← Finset.sum_filter, filter_eq σ v, Finset.sum_pair (ne_tf σ v)]
  ring

theorem pair_ident (a b f0 f1 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < b → 0 < a) :
    a * (f0 * (f0 - (b * f1 + a * f0) / (b + a))) + b * (f1 * (f1 - (b * f1 + a * f0) / (b + a))) =
      a * ((if 0 < b then b / a else 0) / (1 + (if 0 < b then b / a else 0)) * (f1 - f0) ^ 2) := by
  by_cases hb0 : 0 < b
  · have ha0 := hab hb0
    simp only [if_pos hb0]
    field_simp
    ring
  · have : b = 0 := le_antisymm (not_lt.mp hb0) hb
    subst this
    simp only [if_neg hb0]
    by_cases ha0 : a = 0
    · subst ha0; simp
    · field_simp; ring

theorem perV_cmp (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (f : (V → Bool) → ℝ) (v : V) :
    ∑ σ, μ σ * (f σ * (f σ - (μ (Function.update σ v true) * f (Function.update σ v true) +
          μ (Function.update σ v false) * f (Function.update σ v false)) /
        (μ (Function.update σ v true) + μ (Function.update σ v false)))) =
      ∑ σ, μ σ * (rate μ v σ / (1 + rate μ v σ) * Dplus v f σ ^ 2) := by
  rw [sum_split v, sum_split v (fun σ => μ σ * (rate μ v σ / (1 + rate μ v σ) * Dplus v f σ ^ 2))]
  apply Finset.sum_congr rfl; intro σ _
  by_cases hv : σ v = false
  · simp only [if_pos hv]
    have e3 : Function.update σ v false = σ := by rw [← hv]; simp
    have hle : σ ≤ Function.update σ v true := by
      intro w; by_cases hw : w = v
      · subst hw; simp [hv]
      · simp [Function.update_of_ne hw]
    have hr : rate μ v (Function.update σ v true) = 0 := by simp [rate]
    simp only [Function.update_idem, Function.update_self, e3, hr]
    have hrs : rate μ v σ = if 0 < μ (Function.update σ v true) then μ (Function.update σ v true) / μ σ else 0 := by
      unfold rate; simp [hv]
    rw [hrs]
    have := pair_ident (μ σ) (μ (Function.update σ v true)) (f σ) (f (Function.update σ v true)) (hμ.nonneg _) (hμ.nonneg _)
      (fun h => hμ.downClosed _ _ hle h)
    have hD : Dplus v f σ = f (Function.update σ v true) - f σ := rfl
    have hD2 : Dplus v f (Function.update σ v true) = 0 := by simp [Dplus]
    rw [hD2, hD]
    have z : μ (Function.update σ v true) * ((0:ℝ) / (1 + 0) * 0 ^ 2) = 0 := by simp
    rw [z, add_zero]
    exact this
  · simp [hv]

end HardCoreBochner.Dev.Cmp
end

section
namespace HardCoreBochner

open scoped BigOperators
open Matrix HardCoreBochner.Dev.Base HardCoreBochner.Dev.Cmp

theorem dir_formula {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (f : (V → Bool) → ℝ) :
    dirP μ (MarkovMixing.glauber μ) f =
        (1 / (Fintype.card V : ℝ)) *
          ∑ v, expect μ (fun σ => rate μ v σ / (1 + rate μ v σ) * Dplus v f σ ^ 2) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold dirP ip expect
  have hp : ∀ σ, f σ - (MarkovMixing.glauber μ *ᵥ f) σ =
      (Fintype.card V : ℝ)⁻¹ * ∑ v, (f σ - (μ (Function.update σ v true) * f (Function.update σ v true) +
          μ (Function.update σ v false) * f (Function.update σ v false)) /
        (μ (Function.update σ v true) + μ (Function.update σ v false))) := by
    intro σ
    rw [glauber_apply, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  simp only [hp]
  have : ∀ σ, μ σ * (f σ * ((Fintype.card V : ℝ)⁻¹ * ∑ v, (f σ - (μ (Function.update σ v true) * f (Function.update σ v true) +
          μ (Function.update σ v false) * f (Function.update σ v false)) /
        (μ (Function.update σ v true) + μ (Function.update σ v false))))) =
      (Fintype.card V : ℝ)⁻¹ * ∑ v, μ σ * (f σ * (f σ - (μ (Function.update σ v true) * f (Function.update σ v true) +
          μ (Function.update σ v false) * f (Function.update σ v false)) /
        (μ (Function.update σ v true) + μ (Function.update σ v false)))) := by
    intro σ
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _; ring
  rw [Finset.sum_congr rfl (fun σ _ => this σ), ← Finset.mul_sum, Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun v _ => perV_cmp μ hμ f v), one_div]

theorem chk_comparison_display {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (f : (V → Bool) → ℝ) :
    dirP μ (MarkovMixing.glauber μ) f =
        (1 / (Fintype.card V : ℝ)) *
          ∑ v, expect μ (fun σ => rate μ v σ / (1 + rate μ v σ) * Dplus v f σ ^ 2) ∧
      (∑ v, expect μ (fun σ => rate μ v σ * Dplus v f σ ^ 2)) /
          ((1 + rmax μ) * Fintype.card V) ≤
        (1 / (Fintype.card V : ℝ)) *
          ∑ v, expect μ (fun σ => rate μ v σ / (1 + rate μ v σ) * Dplus v f σ ^ 2) ∧
      (∑ v, expect μ (fun σ => rate μ v σ * Dplus v f σ ^ 2)) /
          ((1 + rmax μ) * Fintype.card V) =
        ip μ f (fun σ => -gen μ f σ) / ((1 + rmax μ) * Fintype.card V) := by
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hrate : ∀ σ v, 0 ≤ rate μ v σ := by
    intro σ v; unfold rate; split_ifs
    · exact div_nonneg (hμ.nonneg _) (hμ.nonneg _)
    · exact le_rfl
  have hbdd : ∀ σ v, 0 < μ σ → rate μ v σ ≤ rmax μ := by
    intro σ v hp
    unfold rmax
    exact le_ciSup (f := fun p : {σ : V → Bool // 0 < μ σ} × V => rate μ p.2 p.1.1)
      (Finite.bddAbove_range _) (⟨⟨σ, hp⟩, v⟩ : {σ : V → Bool // 0 < μ σ} × V)
  have hrm : 0 ≤ rmax μ := by
    have : ∃ σ, 0 < μ σ := by
      by_contra h; push Not at h
      have : ∑ σ, μ σ = 0 := Finset.sum_eq_zero (fun σ _ => le_antisymm (h σ) (hμ.nonneg σ))
      linarith [hμ.sum_eq_one]
    obtain ⟨σ, hσ⟩ := this
    obtain ⟨v⟩ := ‹Nonempty V›
    exact le_trans (hrate σ v) (hbdd σ v hσ)
  have hpos : 0 < (1 + rmax μ) * Fintype.card V := by positivity
  refine ⟨dir_formula μ hμ f, ?_, ?_⟩
  · rw [div_le_iff₀ hpos]
    have hterm : ∀ v, expect μ (fun σ => rate μ v σ * Dplus v f σ ^ 2) ≤
        (1 + rmax μ) * expect μ (fun σ => rate μ v σ / (1 + rate μ v σ) * Dplus v f σ ^ 2) := by
      intro v
      unfold expect
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro σ _
      by_cases hp : 0 < μ σ
      · have h1 := hrate σ v
        have h2 := hbdd σ v hp
        have : rate μ v σ ≤ (1 + rmax μ) * (rate μ v σ / (1 + rate μ v σ)) := by
          rw [mul_div_assoc', le_div_iff₀ (by linarith)]
          nlinarith
        have h3 : 0 ≤ Dplus v f σ ^ 2 := sq_nonneg _
        have : rate μ v σ * Dplus v f σ ^ 2 ≤ (1 + rmax μ) * (rate μ v σ / (1 + rate μ v σ)) * Dplus v f σ ^ 2 :=
          mul_le_mul_of_nonneg_right this h3
        nlinarith [hp]
      · have : μ σ = 0 := le_antisymm (not_lt.mp hp) (hμ.nonneg _)
        simp [this]
    calc ∑ v, expect μ (fun σ => rate μ v σ * Dplus v f σ ^ 2)
        ≤ ∑ v, (1 + rmax μ) * expect μ (fun σ => rate μ v σ / (1 + rate μ v σ) * Dplus v f σ ^ 2) :=
          Finset.sum_le_sum (fun v _ => hterm v)
      _ = _ := by rw [← Finset.mul_sum]; field_simp
  · congr 1
    have := (lemma_2_1 μ hμ f f).1
    have h2 : ∑ v, expect μ (fun σ => rate μ v σ * Dplus v f σ ^ 2) = ∑ v, expect μ (fun σ => rate μ v σ * Dplus v f σ * Dplus v f σ) := by
      apply Finset.sum_congr rfl; intro v _; unfold expect; apply Finset.sum_congr rfl; intro σ _; ring
    rw [h2, ← this]
    unfold ip expect; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro σ _; ring

end HardCoreBochner
end

theorem solution : type_of% @HardCoreBochner.chk_comparison_display := @HardCoreBochner.chk_comparison_display
