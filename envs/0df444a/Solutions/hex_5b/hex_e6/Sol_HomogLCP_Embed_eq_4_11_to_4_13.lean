-- Prove2me | solution 1 for HomogLCP.Embed.eq_4_11_to_4_13
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T20:53:44.388063+00:00
-- url     : https://prove2.me/submissions/ac8ad126-bd15-4ec7-b132-8be3e3ced68d

import Mathlib
import Definitions.hex_2d.hex_89.Def_HomogLCP_Embed_MonotoneOp
import Definitions.hex_43.hex_61.Def_HomogLCP_Embed_Setting

open Matrix HomogLCP.Embed

/-- The monotonicity condition against `ℱ(z, τ)` with `p_τ = 0` is an affine inequality. -/
lemma homoglcp_key {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (q : Fin d → ℝ)
    (p r : (Fin d → ℝ) × ℝ) (hp : p.2 = 0)
    (h : ∀ a ∈ embF M q, 0 ≤ pair (a.2 - r) (a.1 - p)) (z : Fin d → ℝ) (τ : ℝ) (hτ : 0 < τ) :
    0 ≤ r.1 ⬝ᵥ p.1 - z ⬝ᵥ (Mᵀ *ᵥ p.1 + r.1) - τ * (q ⬝ᵥ p.1 + r.2) := by
  have := h ((z, τ), (M *ᵥ z + τ • q, -(z ⬝ᵥ (M *ᵥ z)) / τ - z ⬝ᵥ q)) ⟨hτ, rfl⟩
  have e1 : (M *ᵥ z) ⬝ᵥ p.1 = z ⬝ᵥ (Mᵀ *ᵥ p.1) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [pair, Prod.fst_sub, Prod.snd_sub, hp, sub_zero] at this
  simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_add,
    smul_eq_mul, e1] at this ⊢
  have e2 : (-(z ⬝ᵥ (M *ᵥ z)) / τ - z ⬝ᵥ q - r.2) * τ
      = -(z ⬝ᵥ (M *ᵥ z)) - τ * (z ⬝ᵥ q) - τ * r.2 := by field_simp
  rw [e2] at this
  have e3 : (M *ᵥ z) ⬝ᵥ z = z ⬝ᵥ (M *ᵥ z) := dotProduct_comm _ _
  rw [dotProduct_comm q z, dotProduct_comm r.1 z] at *
  nlinarith [e3]

theorem solution {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (q : Fin d → ℝ)
    (hM : (M + Mᵀ).PosSemidef) :
    ∀ p r : (Fin d → ℝ) × ℝ, p.2 = 0 →
      (∀ a ∈ embF M q, 0 ≤ pair (a.2 - r) (a.1 - p)) →
        p.1 ⬝ᵥ (M *ᵥ p.1) = 0 ∧ M *ᵥ p.1 = r.1 ∧ r.2 ≤ -(p.1 ⬝ᵥ q) := by
  intro p r hp h
  have K := homoglcp_key M q p r hp h
  set w := Mᵀ *ᵥ p.1 + r.1 with hw
  set c := q ⬝ᵥ p.1 + r.2 with hc
  set a := r.1 ⬝ᵥ p.1 with ha
  have hw0 : w = 0 := by
    by_contra hne
    have hpos : 0 < w ⬝ᵥ w := by
      rcases (dotProduct_self_eq_zero.not.mpr hne |> lt_of_le_of_ne (dotProduct_self_star_nonneg w) ∘ Ne.symm) with h'
      simpa using h'
    have := K (((|a - c| + 1) / (w ⬝ᵥ w)) • w) 1 one_pos
    rw [smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
    linarith [le_abs_self (a - c)]
  have hc0 : c ≤ 0 := by
    by_contra hne
    push Not at hne
    have := K 0 ((|a| + 1) / c) (by positivity)
    rw [zero_dotProduct, div_mul_cancel₀ _ hne.ne'] at this
    linarith [le_abs_self a]
  have ha0 : 0 ≤ a := by
    rcases hc0.lt_or_eq with hlt | heq
    · by_contra hne
      push Not at hne
      have := K 0 (a / (2 * c)) (div_pos_of_neg_of_neg hne (by linarith))
      rw [zero_dotProduct] at this
      have : a / (2 * c) * c = a / 2 := by field_simp; exact mul_div_cancel_right₀ a hlt.ne
      linarith
    · have := K 0 1 one_pos
      rw [zero_dotProduct, heq] at this
      linarith
  have hr : r.1 = -(Mᵀ *ᵥ p.1) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hw0
  have hTp : (Mᵀ *ᵥ p.1) ⬝ᵥ p.1 = p.1 ⬝ᵥ (M *ᵥ p.1) := by
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hsum : p.1 ⬝ᵥ ((M + Mᵀ) *ᵥ p.1) = 2 * (p.1 ⬝ᵥ (M *ᵥ p.1)) := by
    rw [add_mulVec, dotProduct_add, dotProduct_comm p.1 (Mᵀ *ᵥ p.1), hTp]; ring
  have hnn : 0 ≤ p.1 ⬝ᵥ ((M + Mᵀ) *ᵥ p.1) := by
    simpa using hM.dotProduct_mulVec_nonneg p.1
  have hle : p.1 ⬝ᵥ (M *ᵥ p.1) ≤ 0 := by
    have : a = -(p.1 ⬝ᵥ (M *ᵥ p.1)) := by rw [ha, hr, neg_dotProduct, hTp]
    linarith
  have h0 : p.1 ⬝ᵥ (M *ᵥ p.1) = 0 := by linarith
  have hz : (M + Mᵀ) *ᵥ p.1 = 0 := by
    have := (hM.dotProduct_mulVec_zero_iff p.1).mp (by simp [hsum, h0])
    exact this
  refine ⟨h0, ?_, ?_⟩
  · rw [hr, eq_neg_iff_add_eq_zero, ← add_mulVec]; exact hz
  · rw [dotProduct_comm]; linarith
