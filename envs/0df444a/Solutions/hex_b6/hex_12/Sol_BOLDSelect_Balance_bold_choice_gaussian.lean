-- Prove2me | solution 1 for BOLDSelect.Balance.bold_choice_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:23:56.570198+00:00
-- url     : https://prove2.me/submissions/ceda2b47-3d8c-4e3c-a8a3-9aa1c4a7a33a

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_9f.hex_d3.Thm_BOLDSelect_Balance_gammaRate_gaussian
import Theorems.hex_2a.hex_d2.Thm_BOLDSelect_Balance_balanceSum_gaussian_gt_one_iff

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hN : ∀ x, 0 < N x) (b : Fin M)
    (hb : argmaxSet θ = {b}) (c : Fin M) :
    BOLDChoice Fam N θ c ↔
      (((N b : ℝ) ^ 2 / s b < ∑ x ∈ Finset.univ.erase b, (N x : ℝ) ^ 2 / s x) → c = b) ∧
      (¬ ((N b : ℝ) ^ 2 / s b < ∑ x ∈ Finset.univ.erase b, (N x : ℝ) ^ 2 / s x) →
        c ≠ b ∧ ∀ x, x ≠ b →
          (θ c - θ b) ^ 2 / ((s b : ℝ) / N b + (s c : ℝ) / N c) ≤
            (θ x - θ b) ^ 2 / ((s b : ℝ) / N b + (s x : ℝ) / N x)) := by
  have hspos : ∀ x, 0 < (s x : ℝ) := fun x =>
    lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))
  have hNpos : ∀ x, (0 : ℝ) < N x := fun x => by exact_mod_cast hN x
  have hθ : ∀ x, x ≠ b → θ x ≠ θ b := by
    intro x hx he
    have hbm : b ∈ argmaxSet θ := by rw [hb]; exact Finset.mem_singleton_self _
    have hxm : x ∈ argmaxSet θ := by
      unfold argmaxSet at hbm ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbm ⊢
      intro z; rw [he]; exact hbm z
    rw [hb, Finset.mem_singleton] at hxm
    exact hx hxm
  have hbal := balanceSum_gaussian_gt_one_iff Fam s hs hFam N θ b hN hθ
  have hgam : ∀ x, gammaRate Fam N θ b x = ENNReal.ofReal ((θ b - θ x) ^ 2 /
      (2 * ((s b : ℝ) / N b + (s x : ℝ) / N x))) := fun x =>
    gammaRate_gaussian Fam s hs hFam N θ b x (hN b) (hN x)
  have hcmp : ∀ x y, gammaRate Fam N θ b x ≤ gammaRate Fam N θ b y ↔
      (θ x - θ b) ^ 2 / ((s b : ℝ) / N b + (s x : ℝ) / N x) ≤
        (θ y - θ b) ^ 2 / ((s b : ℝ) / N b + (s y : ℝ) / N y) := by
    intro x y
    rw [hgam, hgam, ENNReal.ofReal_le_ofReal_iff (by
      have := hspos b; have := hspos y; have := hNpos b; have := hNpos y; positivity)]
    have e : ∀ z, (θ b - θ z) ^ 2 / (2 * ((s b : ℝ) / N b + (s z : ℝ) / N z))
        = ((θ z - θ b) ^ 2 / ((s b : ℝ) / N b + (s z : ℝ) / N z)) / 2 := by
      intro z; rw [div_div, mul_comm ((s b : ℝ) / N b + (s z : ℝ) / N z) 2]; ring
    rw [e, e]
    constructor
    · intro h; linarith
    · intro h; linarith
  have hcard : (argmaxSet θ).card = 1 := by rw [hb]; rfl
  constructor
  · rintro ⟨-, h2⟩
    obtain ⟨h21, h22⟩ := h2 b hb
    refine ⟨fun h => h21 (hbal.2 h), fun h => ?_⟩
    obtain ⟨hcb, hmin⟩ := h22 (fun h' => h (hbal.1 h'))
    exact ⟨hcb, fun x hx => (hcmp c x).1 (hmin x hx)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => absurd hcard h, fun b' hb' => ?_⟩
    have hbb : b' = b := by
      rw [hb] at hb'
      exact (Finset.singleton_inj.1 hb').symm
    subst hbb
    refine ⟨fun h => h1 (hbal.1 h), fun h => ?_⟩
    obtain ⟨hcb, hmin⟩ := h2 (fun h' => h (hbal.2 h'))
    exact ⟨hcb, fun x hx => (hcmp c x).2 (hmin x hx)⟩
