-- Prove2me | solution 1 for DeGiorgi.superStepConstInv_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:19:58.316546+00:00
-- url     : https://prove2.me/submissions/2d3140d9-d940-452a-9791-18a8a1452451

import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
import Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
import Theorems.hex_3c.hex_43.Thm_DeGiorgi_moserExponentSeq_pos
import Theorems.hex_33.hex_d1.Thm_DeGiorgi_moserRadius_gap
import Theorems.hex_33.hex_1f.Thm_DeGiorgi_one_le_C_MoserAnchor
import Theorems.hex_5a.hex_97.Thm_DeGiorgi_one_lt_moserChi
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {p₀ : ℝ} (hp₀ : 0 < p₀) (i : ℕ) :
    superStepConstInv (d := d) A p₀ i ≤
      (16 * C_MoserAnchor d * (A.1.Λ * p₀ ^ 2 + 1) *
        (4 * moserChi d ^ 2) ^ i) ^
        (1 / moserExponentSeq d p₀ i) := by
  unfold superStepConstInv
  apply Real.rpow_le_rpow
  · -- Nonnegativity of the base
    apply mul_nonneg
    · exact div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_MoserAnchor (d := d)))
        (sq_nonneg _)
    · nlinarith [A.1.Λ_nonneg, sq_nonneg (moserExponentSeq d p₀ i / (1 + moserExponentSeq d p₀ i))]
  · -- Main bound
    have hp_i := moserExponentSeq_pos (d := d) hd hp₀ i
    have hgap_eq : C_MoserAnchor d / (moserRadius i - moserRadius (i + 1)) ^ 2 =
        C_MoserAnchor d * (4 : ℝ) ^ (i + 2) := by
      rw [moserRadius_gap]
      have hsq : (((1 / 2 : ℝ) ^ (i + 2)) ^ 2) = (1 / 4 : ℝ) ^ (i + 2) := by
        rw [← pow_mul, show (i + 2) * 2 = 2 * (i + 2) by ring, pow_mul]; norm_num
      rw [hsq, div_eq_mul_inv,
        show (((1 / 4 : ℝ) ^ (i + 2))⁻¹) = (4 : ℝ) ^ (i + 2) by
          rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_pow]; norm_num]
    have hpow4 : (4 : ℝ) ^ (i + 2) = 16 * 4 ^ i := by rw [pow_add]; ring
    -- pₙ/(1+pₙ) ≤ pₙ, so Λ(pₙ/(1+pₙ))² ≤ Λpₙ²
    have hratio_le : (moserExponentSeq d p₀ i / (1 + moserExponentSeq d p₀ i)) ^ 2 ≤
        (moserExponentSeq d p₀ i) ^ 2 := by
      have hdiv_le : moserExponentSeq d p₀ i / (1 + moserExponentSeq d p₀ i) ≤
          moserExponentSeq d p₀ i :=
        div_le_self hp_i.le (by linarith)
      have hdiv_nonneg : 0 ≤ moserExponentSeq d p₀ i / (1 + moserExponentSeq d p₀ i) :=
        div_nonneg hp_i.le (by linarith)
      nlinarith [sq_nonneg (moserExponentSeq d p₀ i - moserExponentSeq d p₀ i / (1 + moserExponentSeq d p₀ i))]
    -- pₙ² = p₀² · χ^{2i}
    have hseq_sq : (moserExponentSeq d p₀ i) ^ 2 = p₀ ^ 2 * (moserChi d) ^ (2 * i) := by
      rw [moserExponentSeq]; ring
    -- Combine: Λ(pₙ/(1+pₙ))² + 1 ≤ (Λp₀² + 1) · χ^{2i}
    have hcoeff_le :
        A.1.Λ * (moserExponentSeq d p₀ i / (1 + moserExponentSeq d p₀ i)) ^ 2 + 1 ≤
          (A.1.Λ * p₀ ^ 2 + 1) * (moserChi d ^ 2) ^ i := by
      have hchi_sq_ge_one : 1 ≤ (moserChi d ^ 2) ^ i :=
        one_le_pow₀ (by nlinarith [one_lt_moserChi (d := d) hd])
      have hΛratio :
          A.1.Λ * (moserExponentSeq d p₀ i / (1 + moserExponentSeq d p₀ i)) ^ 2 ≤
            A.1.Λ * p₀ ^ 2 * (moserChi d ^ 2) ^ i := by
        calc A.1.Λ * (moserExponentSeq d p₀ i / (1 + moserExponentSeq d p₀ i)) ^ 2
            ≤ A.1.Λ * (moserExponentSeq d p₀ i) ^ 2 :=
              mul_le_mul_of_nonneg_left hratio_le A.1.Λ_nonneg
          _ = A.1.Λ * (p₀ ^ 2 * (moserChi d) ^ (2 * i)) := by rw [hseq_sq]
          _ = A.1.Λ * p₀ ^ 2 * (moserChi d ^ 2) ^ i := by rw [pow_mul]; ring
      nlinarith
    rw [hgap_eq, hpow4]
    calc C_MoserAnchor d * (16 * 4 ^ i) *
            (A.1.Λ * (moserExponentSeq d p₀ i / (1 + moserExponentSeq d p₀ i)) ^ 2 + 1)
        ≤ C_MoserAnchor d * (16 * 4 ^ i) *
            ((A.1.Λ * p₀ ^ 2 + 1) * (moserChi d ^ 2) ^ i) := by
          gcongr
          exact mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_MoserAnchor (d := d)))
            (by positivity)
      _ = 16 * C_MoserAnchor d * (A.1.Λ * p₀ ^ 2 + 1) * (4 * moserChi d ^ 2) ^ i := by
          rw [show (4 * moserChi d ^ 2) ^ i = 4 ^ i * (moserChi d ^ 2) ^ i by rw [mul_pow]]
          ring
  · exact div_nonneg (by norm_num) (moserExponentSeq_pos (d := d) hd hp₀ i).le
end DeGiorgi
