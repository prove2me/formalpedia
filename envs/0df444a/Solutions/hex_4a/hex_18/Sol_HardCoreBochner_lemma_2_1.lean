-- Prove2me | solution 1 for HardCoreBochner.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:16:15.391567+00:00
-- url     : https://prove2.me/submissions/411ccd30-1947-4772-a5cf-491a4097e827

import Definitions.hex_9f.hex_25.Def_HardCoreBochner_IsDownClosedLaw
import Definitions.hex_99.hex_87.Def_HardCoreBochner_gen
import Definitions.hex_2e.hex_cc.Def_HardCoreBochner_ip
import Definitions.hex_60.hex_1a.Def_HardCoreBochner_pinGen

section
namespace HardCoreBochner.Dev.Base

open scoped BigOperators
open HardCoreBochner

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mu_rate (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (v : V) (σ : V → Bool) :
    μ σ * rate μ v σ = if σ v = false then μ (Function.update σ v true) else 0 := by
  unfold rate
  by_cases h1 : σ v = false
  · by_cases h2 : 0 < μ (Function.update σ v true)
    · have hle : σ ≤ Function.update σ v true := by
        intro w
        by_cases hw : w = v
        · subst hw; simp [h1]
        · simp [Function.update_of_ne hw]
      have hpos : 0 < μ σ := hμ.downClosed _ _ hle h2
      simp [h1, h2, mul_div_cancel₀ _ hpos.ne']
    · have : μ (Function.update σ v true) = 0 := le_antisymm (not_lt.mp h2) (hμ.nonneg _)
      simp [h1, this]
  · simp [h1]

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
namespace HardCoreBochner

open scoped BigOperators

namespace Dev.L21
open HardCoreBochner.Dev.Base

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem perV (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (f g : (V → Bool) → ℝ) (v : V) :
    ∑ σ, μ σ * (f σ * (rate μ v σ * Dplus v g σ + Dminus v g σ)) =
      -∑ σ, μ σ * (rate μ v σ * Dplus v f σ * Dplus v g σ) := by
  rw [sum_split v, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hv : σ v = false
  · simp only [hv, if_true]
    have h1 := mu_rate μ hμ v σ
    have h2 := mu_rate μ hμ v (Function.update σ v true)
    simp only [hv, if_true, Function.update_self, Bool.true_eq_false, if_false] at h1 h2
    have e3 : Function.update σ v false = σ := by rw [← hv]; simp
    have e1 : Dminus v g σ = 0 := by simp [Dminus, e3]
    have e2 : Dminus v g (Function.update σ v true) = g σ - g (Function.update σ v true) := by
      simp [Dminus, e3]
    rw [e1, e2]
    unfold Dplus
    simp only [Function.update_idem]
    have : μ σ * (f σ * (rate μ v σ * (g (Function.update σ v true) - g σ) + 0)) =
        (μ σ * rate μ v σ) * (f σ * (g (Function.update σ v true) - g σ)) := by ring
    rw [this, h1]
    have : μ (Function.update σ v true) * (f (Function.update σ v true) *
        (rate μ v (Function.update σ v true) * (g (Function.update σ v true) - g (Function.update σ v true)) + (g σ - g (Function.update σ v true)))) = 
        μ (Function.update σ v true) * (f (Function.update σ v true) * (g σ - g (Function.update σ v true))) := by simp
    rw [this]
    have : μ σ * rate μ v σ = μ (Function.update σ v true) := h1
    have h3 : μ σ * (rate μ v σ * (f (Function.update σ v true) - f σ) * (g (Function.update σ v true) - g σ)) =
       μ (Function.update σ v true) * ((f (Function.update σ v true) - f σ) * (g (Function.update σ v true) - g σ)) := by
      rw [← this]; ring
    rw [h3]; ring
  · have h1 := mu_rate μ hμ v σ
    rw [if_neg hv] at h1
    have : μ σ * (rate μ v σ * Dplus v f σ * Dplus v g σ) = (μ σ * rate μ v σ) * Dplus v f σ * Dplus v g σ := by ring
    rw [if_neg hv, this, h1]; simp

end Dev.L21

theorem chk_lemma_2_1 {V : Type*} [Fintype V] [DecidableEq V] (μ : (V → Bool) → ℝ)
    (hμ : IsDownClosedLaw μ) (f g : (V → Bool) → ℝ) :
    -ip μ f (gen μ g) = ∑ v, expect μ (fun σ => rate μ v σ * Dplus v f σ * Dplus v g σ) ∧
      ip μ f (gen μ g) = ip μ (gen μ f) g := by
  have key : ∀ f g : (V → Bool) → ℝ, -ip μ f (gen μ g) = ∑ v, expect μ (fun σ => rate μ v σ * Dplus v f σ * Dplus v g σ) := by
    intro f g
    unfold ip expect gen
    simp only [Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro v _
    rw [Dev.L21.perV μ hμ f g v]
    simp only [mul_assoc, neg_neg]
  refine ⟨key f g, ?_⟩
  have h1 := key f g
  have h2 := key g f
  have : ∑ v, expect μ (fun σ => rate μ v σ * Dplus v f σ * Dplus v g σ) =
      ∑ v, expect μ (fun σ => rate μ v σ * Dplus v g σ * Dplus v f σ) := by
    apply Finset.sum_congr rfl; intro v _; unfold expect; apply Finset.sum_congr rfl; intro σ _; ring
  have h3 : ip μ g (gen μ f) = ip μ (gen μ f) g := by unfold ip expect; apply Finset.sum_congr rfl; intro σ _; ring
  linarith

end HardCoreBochner
end

theorem solution : type_of% @HardCoreBochner.chk_lemma_2_1 := @HardCoreBochner.chk_lemma_2_1
