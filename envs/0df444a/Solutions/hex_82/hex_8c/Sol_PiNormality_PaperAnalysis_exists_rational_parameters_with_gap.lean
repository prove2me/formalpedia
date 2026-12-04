-- Prove2me | solution 1 for PiNormality.PaperAnalysis.exists_rational_parameters_with_gap
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T07:29:28.079795+00:00
-- url     : https://prove2.me/submissions/6a07a3c6-30bc-4952-8dc6-1966dbdb3806

import Theorems.hex_f9.hex_c8.Thm_OAI_PiExponent_exists_rational_parameters
import Mathlib
theorem solution (nu : ℝ) (hnu : 1<nu) :
    ∃ theta A B C eta : ℚ,
      0<(theta:ℝ) ∧ (theta:ℝ)<A ∧ (A:ℝ)<B ∧ (B:ℝ)<1 ∧
      (A:ℝ)^2<theta ∧ (B:ℝ) < min (1/(C:ℝ)) ((C:ℝ)*theta) ∧
      1<(A:ℝ)/theta ∧ (A:ℝ)/theta<C ∧ (C:ℝ)*theta<1 ∧
      0<(eta:ℝ) ∧ (eta:ℝ)<1 ∧
      0<nu*((A:ℝ)*(1-(eta:ℝ))-(theta:ℝ))-(1-(A:ℝ)*(1-(eta:ℝ))) := by
  obtain ⟨θ, A, B, C, hθ, hθA, hAB, hB, hgap, hC, hBinv, hBC, hCθ⟩ :=
    OAI.PiExponent.exists_rational_parameters (nu + 1) (by linarith)
  have ha := hθ.trans hθA
  have hc : 0 < (C : ℝ) := by linarith
  have hAC : (A : ℝ) * C < 1 := (lt_div_iff₀ hc).mp (hAB.trans hBinv)
  have hsmall : (A : ℝ)^2 < θ := calc
    (A : ℝ)^2 < A * ((C : ℝ) * θ) := by
      simpa [pow_two] using mul_lt_mul_of_pos_left (hAB.trans hBC) ha
    _ = ((A : ℝ) * C) * θ := by ring
    _ < θ := by simpa using mul_lt_mul_of_pos_right hAC hθ
  let gap : ℝ := (nu + 1) * ((A : ℝ) - θ) - (1 - (θ : ℝ))
  have hg : 0 < gap := sub_pos.mpr hgap
  have hden : 0 < (nu + 1) * (A : ℝ) := mul_pos (by linarith) ha
  obtain ⟨η, hη, hηmax⟩ := exists_rat_btwn (lt_min (by norm_num : (0:ℝ) < 1)
    (div_pos hg hden))
  have hηgap := (lt_div_iff₀ hden).mp (hηmax.trans_le (min_le_right _ _))
  refine ⟨θ, A, B, C, η, hθ, hθA, hAB, hB, hsmall, lt_min hBinv hBC,
    (one_lt_div hθ).mpr hθA, (div_lt_iff₀ hθ).mpr (hAB.trans hBC),
    hCθ, hη, hηmax.trans_le (min_le_left _ _), ?_⟩
  dsimp [gap] at hηgap
  nlinarith only [hηgap]
