-- Prove2me | solution 1 for CommonOwnership.Governance.proposition9_monotone
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:42.36723+00:00
-- url     : https://prove2.me/submissions/3eb70acd-e474-4cde-be28-561b5db25ba3

import Mathlib
import Definitions.hex_12.hex_9b.Def_CommonOwnership_Governance_Model
import Definitions.hex_e4.hex_aa.Def_CommonOwnership_Governance_DiversionModel

open CommonOwnership.Governance

private lemma diversion_square (φ β s x : ℝ) :
    2 * φ * divertObj (divCost φ) β s x =
      2 * φ * (β - s) + (1 - β + s) ^ 2 - (φ * x - (1 - β + s)) ^ 2 := by
  unfold divertObj divCost
  ring

private lemma scaled_surplus {φ θ β s : ℝ} {a P : ℝ → ℝ}
    (hβ1 : β ≤ 1) (hφ : 1 ≤ φ) (ha : IsOptDiversion (divCost φ) β a)
    (hs : s ∈ Set.Icc (0 : ℝ) β) :
    2 * φ * jointSurplusDiv (divCost φ) a P θ β s =
      (2 * φ * β + (1 - β) ^ 2 - s ^ 2) * P (lam θ β s) := by
  have hp : 0 < φ := lt_of_lt_of_le zero_lt_one hφ
  have hc : (1 - β + s) / φ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (add_nonneg (sub_nonneg.mpr hβ1) hs.1) hp.le,
      div_le_one_of_le₀ (by linarith only [hs.2, hφ]) hp.le⟩
  have hopt := mul_le_mul_of_nonneg_left ((ha s hs).2 _ hc)
    (show 0 ≤ 2 * φ by positivity)
  rw [diversion_square, diversion_square, mul_div_cancel₀ _ hp.ne', sub_self,
    zero_pow (by decide : 2 ≠ 0), sub_zero] at hopt
  have hx : φ * a s = 1 - β + s := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    exact le_antisymm (by linarith only [hopt]) (sq_nonneg _)
  -- Joint surplus uses the full stake β, i.e. the objective with zero sold.
  have hnu : nuDiv (divCost φ) a β s = divertObj (divCost φ) β 0 (a s) := by
    simp only [nuDiv, divertObj, sub_zero]
  rw [jointSurplusDiv, ← mul_assoc, hnu, diversion_square, hx]
  ring

theorem solution (θ β : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (P : ℝ → ℝ) (hP : ∀ l ∈ Set.Icc (0:ℝ) 1, 0 < P l)
    (φ₁ φ₂ : ℝ) (hφ₁ : 1 ≤ φ₁) (hφ : φ₁ < φ₂) (a₁ a₂ : ℝ → ℝ)
    (ha₁ : IsOptDiversion (divCost φ₁) β a₁) (ha₂ : IsOptDiversion (divCost φ₂) β a₂)
    (s₁ s₂ : ℝ)
    (hs₁ : IsEqOwnership (jointSurplusDiv (divCost φ₁) a₁ P θ β) β s₁)
    (hs₂ : IsEqOwnership (jointSurplusDiv (divCost φ₂) a₂ P θ β) β s₂) : s₁ ≤ s₂ := by
  have hφ₂ := hφ₁.trans hφ.le
  have hp : 0 < φ₁ := zero_lt_one.trans_le hφ₁
  have hp' := hp.trans hφ
  have h₁ := mul_le_mul_of_nonneg_left (hs₁.2 s₂ hs₂.1)
    (show 0 ≤ 2 * φ₁ by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (hs₂.2 s₁ hs₁.1)
    (show 0 ≤ 2 * φ₂ by positivity)
  rw [scaled_surplus hβ1 hφ₁ ha₁ hs₂.1, scaled_surplus hβ1 hφ₁ ha₁ hs₁.1] at h₁
  rw [scaled_surplus hβ1 hφ₂ ha₂ hs₁.1, scaled_surplus hβ1 hφ₂ ha₂ hs₂.1] at h₂
  -- Adding the two optimality inequalities orders the profits.
  have hprofits : P (lam θ β s₁) ≤ P (lam θ β s₂) := by
    by_contra! h
    have hpos := mul_pos (mul_pos (sub_pos.mpr hφ) hβ) (sub_pos.mpr h)
    linarith only [h₁, h₂, hpos]
  have hpos : 0 < P (lam θ β s₁) := by
    apply hP
    unfold lam
    exact ⟨by positivity, div_le_one_of_le₀ (le_add_of_nonneg_left (sq_nonneg _))
      (by positivity)⟩
  have hcoef : 0 ≤ 2 * φ₁ * β + (1 - β) ^ 2 - s₂ ^ 2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hφ₁) hβ.le,
      (sq_le_sq₀ hs₂.1.1 hβ.le).mpr hs₂.1.2]
  by_contra! h
  have hsq := (sq_lt_sq₀ hs₂.1.1 hs₁.1.1).mpr h
  exact (not_lt_of_ge h₁) (lt_of_lt_of_le
    (mul_lt_mul_of_pos_right (sub_lt_sub_left hsq _) hpos)
    (mul_le_mul_of_nonneg_left hprofits hcoef))
