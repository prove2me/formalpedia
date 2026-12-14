-- Prove2me | solution 1 for AnalystRanking.Revelation.claim_3_B1_gl_gt_gh
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:00.087508+00:00
-- url     : https://prove2.me/submissions/65201bb3-cb9f-47a4-90d5-d62c48c92c3b

import Mathlib
import Definitions.hex_67.hex_78.Def_AnalystRanking_Revelation_gl
import Definitions.hex_25.hex_6b.Def_AnalystRanking_Revelation_gh
import Definitions.hex_53.hex_77.Def_AnalystRanking_Revelation_rhoBar
import Definitions.hex_50.hex_fb.Def_AnalystRanking_Revelation_phiBar

open AnalystRanking.Revelation

private lemma threshold_gap (γ ρ φ t : ℝ) (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1)
    (hreg : ρ ≤ rhoBar γ ∨ (rhoBar γ < ρ ∧ φ < phiBar γ ρ))
    (ht : 0 ≤ t) (ht' : t ≤ φ - 1) :
    (ρ * γ * (1 - γ) - (1 - γ) * (γ - 1 / 2)) * t < γ - 1 / 2 := by
  have hg : 0 < 2 * γ := by linarith
  have hb := sub_pos.mpr hγ2
  unfold rhoBar at hreg
  rcases hreg with hr | ⟨hr, hp⟩
  · have hr' := (div_le_iff₀ hg).mp (show 1 / (2 * γ) ≤ 1 - ρ by linarith)
    have hd : ρ * γ * (1 - γ) - (1 - γ) * (γ - 1 / 2) ≤ 0 := by
      linarith only [mul_le_mul_of_nonneg_right hr' hb.le]
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hd ht) (sub_pos.mpr hγ1)
  · have hr' := (lt_div_iff₀ hg).mp (show 1 - ρ < 1 / (2 * γ) by linarith)
    have hd : 0 < ρ * γ * (1 - γ) - (1 - γ) * (γ - 1 / 2) := by
      linarith only [mul_lt_mul_of_pos_right hr' hb]
    dsimp [phiBar] at hp
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht' hd.le)
    linarith only [(lt_div_iff₀ hd).mp hp]

theorem solution (γ ρ φ : ℝ) (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hφ : 1 < φ) (hreg : ρ ≤ rhoBar γ ∨ (rhoBar γ < ρ ∧ φ < phiBar γ ρ)) :
    ∀ σl : ℝ, 0 ≤ σl → σl ≤ 1 → gh γ ρ φ (1, σl) < gl γ ρ φ (1, σl) := by
  intro σl hs hs'
  have hg : 0 < γ := by linarith
  have hb := sub_pos.mpr hγ2
  let t := σl * (φ - 1)
  let C := φ - 1 - t
  let A := 1 + (1 - γ) * (1 - ρ) * t
  let B := 1 + (1 - γ + γ * ρ) * t
  have ht : 0 ≤ t := mul_nonneg hs (sub_nonneg.mpr hφ.le)
  have ht' : t ≤ φ - 1 := mul_le_of_le_one_left (sub_nonneg.mpr hφ.le) hs'
  have hC : 0 ≤ C := sub_nonneg.mpr ht'
  have hA : 0 < A :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hρ1)) ht)
  have hB : 0 < B :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (add_pos hb (mul_pos hg hρ)).le ht)
  have hgap : (1 - γ) * B < γ * A := by
    dsimp [A, B]
    linarith only [threshold_gap γ ρ φ t hγ1 hγ2 hreg ht ht']
  have hnum : (1 - γ) * (B + C) < γ * (A + C) := by
    linarith only [hgap, mul_le_mul_of_nonneg_right (show 1 - γ ≤ γ by linarith) hC]
  have hχ₁ : ρ * γ * (1 - γ) / (1 - γ) = ρ * γ := mul_div_cancel_right₀ _ hb.ne'
  have hχ₂ : ρ * γ * (1 - γ) / γ = ρ * (1 - γ) := by
    rw [mul_right_comm, mul_div_cancel_right₀ _ hg.ne']
  have hH : psiH γ ρ φ (1, σl) = (B + C) / A := by
    simp only [psiH, hχ₁, hχ₂]
    congr 1 <;> dsimp [A, B, C, t] <;> ring
  have hL : psiL γ ρ φ (1, σl) = (A + C) / B := by
    simp only [psiL, hχ₁, hχ₂]
    congr 1 <;> dsimp [A, B, C, t] <;> ring
  rw [gh, gl, hH, hL, div_mul_div_comm, div_mul_div_comm]
  apply (div_lt_div_iff₀ (mul_pos hg hA) (mul_pos hb hB)).mpr
  exact (mul_lt_mul_of_pos_right hnum (mul_pos hb hB)).trans
    (mul_lt_mul_of_pos_left hgap (mul_pos hg (add_pos_of_pos_of_nonneg hA hC)))
