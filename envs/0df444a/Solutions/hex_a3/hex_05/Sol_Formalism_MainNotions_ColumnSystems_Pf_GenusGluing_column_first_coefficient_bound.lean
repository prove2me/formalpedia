-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.column_first_coefficient_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T20:37:54.933505+00:00
-- url     : https://prove2.me/submissions/acee2a7c-c82e-4313-a8b0-01025d5bbbf7

import Definitions.hex_d3.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColNumDef
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Definitions.hex_4f.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXNum
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
theorem _root_.solution {a b' E0 Q Qj k N Y c N1 eps A0 : ℝ} (ha : 0 < a) (hQj0 : 0 < Qj) (hQ : Qj ≤ Q)
    (hN5 : E0 / a + Q / a ≤ eps) (hA0 : (a - E0) / Qj - 1 < A0) (hkb : k * b' ≤ a)
    (hHc : 1 * k ^ 3 * N * Q ^ 4 * c * Y ≤ b') (hN2 : 2 ≤ N) (hY1 : 1 ≤ Y) (heps2 : eps ≤ 1 / 2)
    (hepsk : 1 / k ≤ eps) (hk5 : 5 ≤ k) (hQ1 : 1 ≤ Q) (sq_level_le_degree : 2 * N1 + 3 ≤ k) (hN1 : 1 ≤ N1) (hc0 : 0 ≤ c) :
    0 < A0 ∧ 12 * c + 13 * k * N1 ^ 2 * Q * c ≤ 4 * (eps * A0) := by
  have hk0 : 0 < k := by linarith
  have hQ0 : 0 < Q := by linarith
  have e1 : E0 + Q ≤ eps * a := by
    rw [← add_div, div_le_iff₀ ha] at hN5; exact hN5
  have h5 : a * (1 - eps) < A0 * Qj := by
    have e2 : (a - E0) / Qj - 1 = (a - E0 - Qj) / Qj := by field_simp
    rw [e2, div_lt_iff₀ hQj0] at hA0
    linarith
  have h7 : a * (1 / 2) ≤ a * (1 - eps) := mul_le_mul_of_nonneg_left (by linarith) ha.le
  have hpos : 0 < A0 * Qj := by linarith
  have hA0p : 0 < A0 := (mul_pos_iff_of_pos_right hQj0).1 hpos
  have h6 : A0 * Qj ≤ A0 * Q := mul_le_mul_of_nonneg_left hQ hA0p.le
  have hb2 : 2 * (k ^ 3 * Q ^ 4 * c) ≤ b' := by
    have a5 : 0 ≤ k ^ 3 * Q ^ 4 * c := by positivity
    have a2 : 2 * (k ^ 3 * Q ^ 4 * c) ≤ N * (k ^ 3 * Q ^ 4 * c) := mul_le_mul_of_nonneg_right hN2 a5
    have a6 : 0 ≤ N * (k ^ 3 * Q ^ 4 * c) := by positivity
    have a3 : N * (k ^ 3 * Q ^ 4 * c) * 1 ≤ N * (k ^ 3 * Q ^ 4 * c) * Y := mul_le_mul_of_nonneg_left hY1 a6
    have a4 : 1 * k ^ 3 * N * Q ^ 4 * c * Y = N * (k ^ 3 * Q ^ 4 * c) * Y := by ring
    linarith
  have h8 : k * (2 * (k ^ 3 * Q ^ 4 * c)) ≤ k * b' := mul_le_mul_of_nonneg_left hb2 hk0.le
  have h9 : (k ^ 4 * Q ^ 3 * c) * Q < A0 * Q := by
    have e : (k ^ 4 * Q ^ 3 * c) * Q = k * (2 * (k ^ 3 * Q ^ 4 * c)) * (1 / 2) := by ring
    rw [e]
    linarith
  have h10 : k ^ 4 * Q ^ 3 * c < A0 := lt_of_mul_lt_mul_right h9 hQ0.le
  have h11 : 1 / k * A0 ≤ eps * A0 := mul_le_mul_of_nonneg_right hepsk hA0p.le
  have h12 : 1 / k * (k ^ 4 * Q ^ 3 * c) ≤ 1 / k * A0 := mul_le_mul_of_nonneg_left h10.le (by positivity)
  have h13 : 1 / k * (k ^ 4 * Q ^ 3 * c) = k ^ 3 * Q ^ 3 * c := by field_simp
  have hQ3 : Q ≤ Q ^ 3 := by
    calc Q = Q ^ 1 := (pow_one _).symm
      _ ≤ Q ^ 3 := pow_le_pow_right₀ hQ1 (by norm_num)
  have hkc : 0 ≤ k ^ 3 * c := by positivity
  have h14 : k ^ 3 * c * Q ≤ k ^ 3 * c * Q ^ 3 := mul_le_mul_of_nonneg_left hQ3 hkc
  have h15 : k ^ 3 * c * 1 ≤ k ^ 3 * c * Q := mul_le_mul_of_nonneg_left hQ1 hkc
  have hk3 : (125 : ℝ) ≤ k ^ 3 := by
    calc (125 : ℝ) = 5 ^ 3 := by norm_num
      _ ≤ k ^ 3 := pow_le_pow_left₀ (by norm_num) hk5 3
  have h16 : 125 * c ≤ k ^ 3 * c := mul_le_mul_of_nonneg_right hk3 hc0
  have hN12 : N1 ^ 2 ≤ (k / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hkQc : 0 ≤ k * Q * c := by positivity
  have h17 : N1 ^ 2 * (k * Q * c) ≤ (k / 2) ^ 2 * (k * Q * c) := mul_le_mul_of_nonneg_right hN12 hkQc
  have e3 : 13 * k * N1 ^ 2 * Q * c = 13 * (N1 ^ 2 * (k * Q * c)) := by ring
  have e4 : (k / 2) ^ 2 * (k * Q * c) = (k ^ 3 * c * Q) / 4 := by ring
  have e5 : k ^ 3 * Q ^ 3 * c = k ^ 3 * c * Q ^ 3 := by ring
  refine ⟨hA0p, ?_⟩
  rw [e3]
  linarith
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
