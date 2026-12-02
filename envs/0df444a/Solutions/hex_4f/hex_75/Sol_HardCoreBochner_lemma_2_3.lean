-- Prove2me | solution 1 for HardCoreBochner.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:20:49.564781+00:00
-- url     : https://prove2.me/submissions/426d9437-3054-4d34-9a1b-c996cb942971

import Definitions.hex_9f.hex_25.Def_HardCoreBochner_IsDownClosedLaw
import Definitions.hex_99.hex_87.Def_HardCoreBochner_gen
import Definitions.hex_2e.hex_cc.Def_HardCoreBochner_ip
import Definitions.hex_60.hex_1a.Def_HardCoreBochner_pinGen
import Theorems.hex_4a.hex_18.Thm_HardCoreBochner_lemma_2_1
import Theorems.hex_a0.hex_b2.Thm_HardCoreBochner_lemma_2_2

section
namespace HardCoreBochner.Dev.Base

open scoped BigOperators
open HardCoreBochner

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mu_rate_gen (μ : (V → Bool) → ℝ) (hn : ∀ σ, 0 ≤ μ σ)
    (hd : ∀ σ τ : V → Bool, τ ≤ σ → 0 < μ σ → 0 < μ τ) (v : V) (σ : V → Bool) :
    μ σ * rate μ v σ = if σ v = false then μ (Function.update σ v true) else 0 := by
  unfold rate
  by_cases h1 : σ v = false
  · by_cases h2 : 0 < μ (Function.update σ v true)
    · have hle : σ ≤ Function.update σ v true := by
        intro w
        by_cases hw : w = v
        · subst hw; simp [h1]
        · simp [Function.update_of_ne hw]
      have hpos : 0 < μ σ := hd _ _ hle h2
      simp [h1, h2, mul_div_cancel₀ _ hpos.ne']
    · have : μ (Function.update σ v true) = 0 := le_antisymm (not_lt.mp h2) (hn _)
      simp [h1, this]
  · simp [h1]

theorem mu_rate (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (v : V) (σ : V → Bool) :
    μ σ * rate μ v σ = if σ v = false then μ (Function.update σ v true) else 0 :=
  mu_rate_gen μ hμ.nonneg hμ.downClosed v σ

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
namespace HardCoreBochner.Dev.Gen

open scoped BigOperators
open HardCoreBochner HardCoreBochner.Dev.Base

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mu_rate' (w : (V → Bool) → ℝ) (hn : ∀ σ, 0 ≤ w σ)
    (hd : ∀ σ τ : V → Bool, τ ≤ σ → 0 < w σ → 0 < w τ) (v : V) (σ : V → Bool) :
    w σ * rate w v σ = if σ v = false then w (Function.update σ v true) else 0 := by
  exact mu_rate_gen w hn hd v σ

theorem rate_nonneg (w : (V → Bool) → ℝ) (hn : ∀ σ, 0 ≤ w σ) (v : V) (σ : V → Bool) :
    0 ≤ rate w v σ := by
  unfold rate; split_ifs with h
  · exact div_nonneg (hn _) (hn _)
  · exact le_rfl

theorem perV' (w : (V → Bool) → ℝ) (hn : ∀ σ, 0 ≤ w σ)
    (hd : ∀ σ τ : V → Bool, τ ≤ σ → 0 < w σ → 0 < w τ) (f g : (V → Bool) → ℝ) (v : V) :
    ∑ σ, w σ * (f σ * (rate w v σ * Dplus v g σ + Dminus v g σ)) =
      -∑ σ, w σ * (rate w v σ * Dplus v f σ * Dplus v g σ) := by
  rw [sum_split v, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hv : σ v = false
  · simp only [hv, if_true]
    have h1 := mu_rate' w hn hd v σ
    have h2 := mu_rate' w hn hd v (Function.update σ v true)
    simp only [hv, if_true, Function.update_self, Bool.true_eq_false, if_false] at h1 h2
    have e3 : Function.update σ v false = σ := by rw [← hv]; simp
    have e1 : Dminus v g σ = 0 := by simp [Dminus, e3]
    have e2 : Dminus v g (Function.update σ v true) = g σ - g (Function.update σ v true) := by
      simp [Dminus, e3]
    rw [e1, e2]
    unfold Dplus
    simp only [Function.update_idem]
    have : w σ * (f σ * (rate w v σ * (g (Function.update σ v true) - g σ) + 0)) =
        (w σ * rate w v σ) * (f σ * (g (Function.update σ v true) - g σ)) := by ring
    rw [this, h1]
    have : w (Function.update σ v true) * (f (Function.update σ v true) *
        (rate w v (Function.update σ v true) * (g (Function.update σ v true) - g (Function.update σ v true)) + (g σ - g (Function.update σ v true)))) = 
        w (Function.update σ v true) * (f (Function.update σ v true) * (g σ - g (Function.update σ v true))) := by simp
    rw [this]
    have : w σ * rate w v σ = w (Function.update σ v true) := h1
    have h3 : w σ * (rate w v σ * (f (Function.update σ v true) - f σ) * (g (Function.update σ v true) - g σ)) =
       w (Function.update σ v true) * ((f (Function.update σ v true) - f σ) * (g (Function.update σ v true) - g σ)) := by
      rw [← this]; ring
    rw [h3]; ring
  · have h1 := mu_rate' w hn hd v σ
    rw [if_neg hv] at h1
    have : w σ * (rate w v σ * Dplus v f σ * Dplus v g σ) = (w σ * rate w v σ) * Dplus v f σ * Dplus v g σ := by ring
    rw [if_neg hv, this, h1]; simp

/-- the pinned measure -/
def pin (μ : (V → Bool) → ℝ) (v : V) : (V → Bool) → ℝ := fun σ => μ (Function.update σ v true)

theorem pin_nonneg (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (v : V) : ∀ σ, 0 ≤ pin μ v σ :=
  fun σ => hμ.nonneg _

theorem pin_down (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (v : V) :
    ∀ σ τ : V → Bool, τ ≤ σ → 0 < pin μ v σ → 0 < pin μ v τ := by
  intro σ τ hle hpos
  refine hμ.downClosed _ _ ?_ hpos
  intro w
  by_cases hw : w = v
  · subst hw; simp
  · simp [Function.update_of_ne hw]; exact hle w

theorem rate_pin (μ : (V → Bool) → ℝ) (v u : V) (huv : u ≠ v) (σ : V → Bool) :
    rate (pin μ v) u σ = rate μ u (Function.update σ v true) := by
  unfold rate pin
  simp only [Function.update_comm huv.symm, Function.update_apply, huv, huv.symm, if_false]

end HardCoreBochner.Dev.Gen
end

section
namespace HardCoreBochner

open scoped BigOperators

namespace Dev.L23
open HardCoreBochner.Dev.Base HardCoreBochner.Dev.Gen

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pinE (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (f : (V → Bool) → ℝ) (v : V) :
    expect μ (fun σ => rate μ v σ * Dplus v f σ * pinGen μ v (Dplus v f) σ) ≤ 0 := by
  set h := Dplus v f with hh
  have hz : ∀ σ : V → Bool, σ v = true → h σ = 0 := by
    intro σ hσ
    have : Function.update σ v true = σ := by rw [← hσ]; simp
    simp [hh, Dplus, this]
  have step1 : expect μ (fun σ => rate μ v σ * h σ * pinGen μ v h σ) =
      ∑ σ, pin μ v σ * (h σ * pinGen μ v h σ) := by
    unfold expect
    apply Finset.sum_congr rfl; intro σ _
    have h1 := mu_rate μ hμ v σ
    by_cases hv : σ v = false
    · rw [if_pos hv] at h1
      have : μ σ * (rate μ v σ * h σ * pinGen μ v h σ) = (μ σ * rate μ v σ) * (h σ * pinGen μ v h σ) := by ring
      rw [this, h1]; rfl
    · have hv' : σ v = true := by simpa using hv
      simp [hz σ hv']
  rw [step1]
  have step2 : ∀ σ : V → Bool, pin μ v σ * (h σ * pinGen μ v h σ) =
      ∑ u ∈ Finset.univ.erase v, pin μ v σ * (h σ * (rate (pin μ v) u σ * Dplus u h σ + Dminus u h σ)) := by
    intro σ
    unfold pinGen
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u hu
    rw [rate_pin μ v u (Finset.ne_of_mem_erase hu)]
  simp only [step2]
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro u _
  rw [perV' (pin μ v) (pin_nonneg μ hμ v) (pin_down μ hμ v) h h u]
  apply neg_nonpos.mpr
  apply Finset.sum_nonneg; intro σ _
  have h1 := pin_nonneg μ hμ v σ
  have h2 := rate_nonneg (pin μ v) (pin_nonneg μ hμ v) u σ
  have : pin μ v σ * (rate (pin μ v) u σ * Dplus u h σ * Dplus u h σ) =
      (pin μ v σ * rate (pin μ v) u σ) * (Dplus u h σ)^2 := by ring
  rw [this]; positivity

end Dev.L23

theorem chk_lemma_2_3 {V : Type*} [Fintype V] [DecidableEq V] (μ : (V → Bool) → ℝ)
    (hμ : IsDownClosedLaw μ) (f : (V → Bool) → ℝ) :
    -ip μ f (gen μ f) -
        expect μ (fun σ => ∑ u, ∑ v, rate μ v σ *
          (rate μ u (Function.update σ v true) - rate μ u σ) * Dplus v f σ * Dplus u f σ) ≤
      ip μ (gen μ f) (gen μ f) := by
  have hLL : ip μ (gen μ f) (gen μ f) = ip μ f (gen μ (gen μ f)) :=
    ((lemma_2_1 μ hμ f (gen μ f)).2).symm
  have hB := (lemma_2_1 μ hμ f (gen μ f)).1
  have hB2 := (lemma_2_1 μ hμ f f).1
  -- pointwise commutator identity inside expect
  have hv : ∀ v : V, expect μ (fun σ => rate μ v σ * Dplus v f σ * Dplus v (gen μ f) σ) =
      expect μ (fun σ => rate μ v σ * Dplus v f σ * pinGen μ v (Dplus v f) σ) -
      expect μ (fun σ => rate μ v σ * Dplus v f σ * Dplus v f σ) +
      expect μ (fun σ => ∑ u, rate μ v σ * (rate μ u (Function.update σ v true) - rate μ u σ) *
        Dplus v f σ * Dplus u f σ) := by
    intro v
    unfold expect
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro σ _
    beta_reduce
    by_cases hp : 0 < μ σ
    · by_cases hσv : σ v = false
      · have hs : ∑ u, rate μ v σ * (rate μ u (Function.update σ v true) - rate μ u σ) * Dplus v f σ * Dplus u f σ =
            rate μ v σ * Dplus v f σ * ∑ u, (rate μ u (Function.update σ v true) - rate μ u σ) * Dplus u f σ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
        rw [lemma_2_2 μ hμ v f σ hp hσv, hs]
        ring
      · have : rate μ v σ = 0 := by simp [rate, hσv]
        simp [this]
    · have h0 : μ σ = 0 := le_antisymm (not_lt.mp hp) (hμ.nonneg _)
      simp [h0]
  have hsum : ip μ f (gen μ (gen μ f)) =
      -(∑ v, expect μ (fun σ => rate μ v σ * Dplus v f σ * Dplus v (gen μ f) σ)) := by
    linarith [hB]
  simp only [hv, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have hA : ∑ v, expect μ (fun σ => rate μ v σ * Dplus v f σ * pinGen μ v (Dplus v f) σ) ≤ 0 :=
    Finset.sum_nonpos (fun v _ => Dev.L23.pinE μ hμ f v)
  have hC : ∑ v, expect μ (fun σ => ∑ u, rate μ v σ * (rate μ u (Function.update σ v true) - rate μ u σ) *
        Dplus v f σ * Dplus u f σ) =
      expect μ (fun σ => ∑ u, ∑ v, rate μ v σ *
          (rate μ u (Function.update σ v true) - rate μ u σ) * Dplus v f σ * Dplus u f σ) := by
    unfold expect
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro σ _
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  have hB3 : ∑ v, expect μ (fun σ => rate μ v σ * Dplus v f σ * Dplus v f σ) = -ip μ f (gen μ f) := hB2.symm
  linarith
end HardCoreBochner
end

theorem solution : type_of% @HardCoreBochner.chk_lemma_2_3 := @HardCoreBochner.chk_lemma_2_3
