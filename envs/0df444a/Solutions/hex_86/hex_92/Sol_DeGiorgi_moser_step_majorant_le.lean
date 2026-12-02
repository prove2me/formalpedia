-- Prove2me | solution 1 for DeGiorgi.moser_step_majorant_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:53:38.258921+00:00
-- url     : https://prove2.me/submissions/d1f88484-4fc7-47af-9e7d-75237b70bc2c

import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_51.hex_a4.Thm_DeGiorgi_inv_moserExponentSeq
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_db.hex_5f.Thm_DeGiorgi_moserDecayRatio_nonneg
import Theorems.hex_0f.hex_45.Thm_DeGiorgi_moserExponentSeq_ge_initial
import Theorems.hex_33.hex_d1.Thm_DeGiorgi_moserRadius_gap
import Theorems.hex_33.hex_1f.Thm_DeGiorgi_one_le_C_MoserAnchor
import Theorems.hex_c2.hex_16.Thm_DeGiorgi_one_lt_moserExponentSeq
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀) (n : ℕ) :
    (((C_MoserAnchor d / (moserRadius n - moserRadius (n + 1)) ^ 2) *
        (A.1.Λ *
            (moserExponentSeq d p₀ n / (moserExponentSeq d p₀ n - 1)) ^ 2 + 1)) ^
        (1 / moserExponentSeq d p₀ n)) *
      moserIterMajorant (d := d) A (u := u) p₀ n ≤
      moserIterMajorant (d := d) A (u := u) p₀ (n + 1) := by
  let p_n : ℝ := moserExponentSeq d p₀ n
  have hp₀_pos : 0 < p₀ := by linarith
  have hp_n_gt_one : 1 < p_n := by
    simpa [p_n] using one_lt_moserExponentSeq (d := d) hd hp₀ n
  have hp_n_pos : 0 < p_n := by linarith
  have hp₀_nonneg : 0 ≤ p₀ := by linarith
  have hp_n_ge : p₀ ≤ p_n := by
    simpa [p_n] using moserExponentSeq_ge_initial (d := d) hd hp₀_nonneg n
  have hp₀m1_pos : 0 < p₀ - 1 := by linarith
  have hp_nm1_pos : 0 < p_n - 1 := by linarith
  have hratio_le : p_n / (p_n - 1) ≤ p₀ / (p₀ - 1) := by
    field_simp [hp_nm1_pos.ne', hp₀m1_pos.ne']
    nlinarith
  have hratio_nonneg : 0 ≤ p_n / (p_n - 1) := by positivity
  have hratio₀_nonneg : 0 ≤ p₀ / (p₀ - 1) := by positivity
  have hratio_sq_le :
      (p_n / (p_n - 1)) ^ 2 ≤ (p₀ / (p₀ - 1)) ^ 2 := by
    nlinarith
  have hΛ_ge_one : 1 ≤ A.1.Λ := by
    simpa [A.2] using A.1.hΛ
  have hratio₀_gt_one : 1 < p₀ / (p₀ - 1) := by
    exact (one_lt_div hp₀m1_pos).2 (by nlinarith)
  have hratio₀_sq_ge_one : 1 ≤ (p₀ / (p₀ - 1)) ^ 2 := by
    nlinarith
  have hΛratio_ge_one : 1 ≤ A.1.Λ * (p₀ / (p₀ - 1)) ^ 2 := by
    nlinarith
  have hbracket_le :
      A.1.Λ * (p_n / (p_n - 1)) ^ 2 + 1 ≤
        2 * A.1.Λ * (p₀ / (p₀ - 1)) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hratio_sq_le A.1.Λ_nonneg]
  have hgap_eq :
      C_MoserAnchor d / (moserRadius n - moserRadius (n + 1)) ^ 2 =
        C_MoserAnchor d * (4 : ℝ) ^ (n + 2) := by
    rw [moserRadius_gap]
    have hsq : (((1 / 2 : ℝ) ^ (n + 2)) ^ 2) = (1 / 4 : ℝ) ^ (n + 2) := by
      rw [← pow_mul]
      rw [show (n + 2) * 2 = 2 * (n + 2) by ring]
      rw [pow_mul]
      norm_num
    rw [hsq, div_eq_mul_inv]
    rw [show (((1 / 4 : ℝ) ^ (n + 2))⁻¹) = (4 : ℝ) ^ (n + 2) by
      rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_pow]
      norm_num]
  have hpow4 : (4 : ℝ) ^ (n + 2) = (4 : ℝ) ^ n * 16 := by
    rw [pow_add]
    norm_num
  have harg_nonneg :
      0 ≤
        (C_MoserAnchor d / (moserRadius n - moserRadius (n + 1)) ^ 2) *
          (A.1.Λ * (p_n / (p_n - 1)) ^ 2 + 1) := by
    have hanchor_nonneg : 0 ≤ C_MoserAnchor d := by
      exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_MoserAnchor (d := d))
    refine mul_nonneg ?_ ?_
    · exact div_nonneg hanchor_nonneg (sq_nonneg _)
    · nlinarith [A.1.Λ_nonneg, sq_nonneg (p_n / (p_n - 1))]
  have hgap_nonneg : 0 ≤ C_MoserAnchor d * (4 : ℝ) ^ (n + 2) := by
    have hanchor_nonneg : 0 ≤ C_MoserAnchor d := by
      exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_MoserAnchor (d := d))
    exact mul_nonneg hanchor_nonneg (by positivity)
  have harg_le :
      (C_MoserAnchor d / (moserRadius n - moserRadius (n + 1)) ^ 2) *
          (A.1.Λ * (p_n / (p_n - 1)) ^ 2 + 1) ≤
        moserStepConst (d := d) A p₀ * (4 : ℝ) ^ n := by
    rw [hgap_eq]
    calc
      C_MoserAnchor d * (4 : ℝ) ^ (n + 2) *
          (A.1.Λ * (p_n / (p_n - 1)) ^ 2 + 1)
          ≤ C_MoserAnchor d * (4 : ℝ) ^ (n + 2) *
              (2 * A.1.Λ * (p₀ / (p₀ - 1)) ^ 2) := by
              gcongr
      _ = moserStepConst (d := d) A p₀ * (4 : ℝ) ^ n := by
            rw [hpow4]
            dsimp [moserStepConst]
            ring
  have hprefactor_le :
      ((C_MoserAnchor d / (moserRadius n - moserRadius (n + 1)) ^ 2) *
          (A.1.Λ * (p_n / (p_n - 1)) ^ 2 + 1)) ^ (1 / p_n) ≤
        (moserStepConst (d := d) A p₀ * (4 : ℝ) ^ n) ^ (1 / p_n) := by
    refine Real.rpow_le_rpow harg_nonneg harg_le ?_
    · positivity
  have hprefactor_nonneg :
      0 ≤
        ((C_MoserAnchor d / (moserRadius n - moserRadius (n + 1)) ^ 2) *
          (A.1.Λ * (p_n / (p_n - 1)) ^ 2 + 1)) ^ (1 / p_n) := by
    exact Real.rpow_nonneg harg_nonneg _
  have hstep_pos : 0 < moserStepConst (d := d) A p₀ := by
    have hanchor_pos : 0 < C_MoserAnchor d := by
      exact lt_of_lt_of_le zero_lt_one (one_le_C_MoserAnchor (d := d))
    have hratio₀_pos : 0 < p₀ / (p₀ - 1) := by positivity
    dsimp [moserStepConst]
    positivity
  have hstep_nonneg : 0 ≤ moserStepConst (d := d) A p₀ := hstep_pos.le
  have hq_nonneg : 0 ≤ moserDecayRatio d ^ n := by
    exact pow_nonneg (moserDecayRatio_nonneg (d := d) hd) n
  let S : ℝ := Finset.sum (Finset.range n) (fun i => moserDecayRatio d ^ i)
  let T : ℝ := Finset.sum (Finset.range n) (fun i => (i : ℝ) * moserDecayRatio d ^ i)
  let I : ℝ := (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ p₀ ∂volume)
  have hinner_nonneg :
      0 ≤
        moserStepConst (d := d) A p₀ ^ S * 4 ^ T * I := by
    refine mul_nonneg ?_ ?_
    · refine mul_nonneg ?_ ?_
      · exact Real.rpow_nonneg hstep_nonneg _
      · positivity
    · dsimp [I]
      refine integral_nonneg ?_
      intro x
      positivity
  have hstep_eq :
      ((moserStepConst (d := d) A p₀ * (4 : ℝ) ^ n) ^ (1 / p_n)) *
          moserIterMajorant (d := d) A (u := u) p₀ n =
        moserIterMajorant (d := d) A (u := u) p₀ (n + 1) := by
    rw [moserIterMajorant, moserIterMajorant, Finset.sum_range_succ, Finset.sum_range_succ]
    have hinv : 1 / p_n = moserDecayRatio d ^ n / p₀ := by
      simpa [p_n] using inv_moserExponentSeq (d := d) hd hp₀_pos n
    have hdiv_eq : 1 / p_n = moserDecayRatio d ^ n * (1 / p₀) := by
      rw [hinv]
      ring
    rw [hdiv_eq]
    have hstep4_nonneg : 0 ≤ moserStepConst (d := d) A p₀ * (4 : ℝ) ^ n := by
      exact mul_nonneg hstep_nonneg (by positivity)
    rw [Real.rpow_mul hstep4_nonneg]
    rw [Real.mul_rpow hstep_nonneg (by positivity : 0 ≤ (4 : ℝ) ^ n)]
    have hfour_pow :
        ((4 : ℝ) ^ n) ^ (moserDecayRatio d ^ n) =
          (4 : ℝ) ^ ((n : ℝ) * moserDecayRatio d ^ n) := by
      rw [show ((4 : ℝ) ^ n) = (4 : ℝ) ^ (n : ℝ) by rw [Real.rpow_natCast]]
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4)]
    rw [hfour_pow]
    have hstepFactor_nonneg :
        0 ≤
          moserStepConst (d := d) A p₀ ^ (moserDecayRatio d ^ n) *
            4 ^ ((n : ℝ) * moserDecayRatio d ^ n) := by
      exact mul_nonneg (Real.rpow_nonneg hstep_nonneg _) (by positivity)
    rw [← Real.mul_rpow hstepFactor_nonneg hinner_nonneg]
    calc
      ((moserStepConst (d := d) A p₀ ^ (moserDecayRatio d ^ n) *
          4 ^ ((n : ℝ) * moserDecayRatio d ^ n)) *
        (moserStepConst (d := d) A p₀ ^ S * 4 ^ T * I)) ^ (1 / p₀)
          =
        (moserStepConst (d := d) A p₀ ^
            (moserDecayRatio d ^ n + S) *
          4 ^ (((n : ℝ) * moserDecayRatio d ^ n) + T) * I) ^ (1 / p₀) := by
            congr 1
            calc
              (moserStepConst (d := d) A p₀ ^ (moserDecayRatio d ^ n) *
                    4 ^ ((n : ℝ) * moserDecayRatio d ^ n)) *
                  (moserStepConst (d := d) A p₀ ^ S * 4 ^ T * I)
                  =
                (moserStepConst (d := d) A p₀ ^ (moserDecayRatio d ^ n) *
                    moserStepConst (d := d) A p₀ ^ S) *
                  ((4 ^ ((n : ℝ) * moserDecayRatio d ^ n) *
                      4 ^ T) * I) := by
                      ring
              _ =
                (moserStepConst (d := d) A p₀ ^ (moserDecayRatio d ^ n + S)) *
                  ((4 ^ (((n : ℝ) * moserDecayRatio d ^ n) + T)) * I) := by
                      rw [← Real.rpow_add hstep_pos, ← Real.rpow_add (by positivity : 0 < (4 : ℝ))]
              _ =
                moserStepConst (d := d) A p₀ ^ (moserDecayRatio d ^ n + S) *
                  4 ^ (((n : ℝ) * moserDecayRatio d ^ n) + T) * I := by
                    ring
      _ =
        ((moserStepConst (d := d) A p₀ ^
            (Finset.sum (Finset.range n) (fun i => moserDecayRatio d ^ i) +
              moserDecayRatio d ^ n) *
          4 ^ (Finset.sum (Finset.range n)
              (fun i => (i : ℝ) * moserDecayRatio d ^ i) +
                (n : ℝ) * moserDecayRatio d ^ n) * I) ^ (1 / p₀)) := by
            simp [S, T, add_comm]
  have hmajorant_nonneg :
      0 ≤ moserIterMajorant (d := d) A (u := u) p₀ n := by
    simpa [moserIterMajorant, S, T, I] using
      (Real.rpow_nonneg hinner_nonneg (1 / p₀))
  simpa [p_n] using
    (calc
    (((C_MoserAnchor d / (moserRadius n - moserRadius (n + 1)) ^ 2) *
        (A.1.Λ * (p_n / (p_n - 1)) ^ 2 + 1)) ^ (1 / p_n)) *
        moserIterMajorant (d := d) A (u := u) p₀ n
        ≤ ((moserStepConst (d := d) A p₀ * (4 : ℝ) ^ n) ^ (1 / p_n)) *
            moserIterMajorant (d := d) A (u := u) p₀ n := by
            exact mul_le_mul_of_nonneg_right hprefactor_le hmajorant_nonneg
    _ = moserIterMajorant (d := d) A (u := u) p₀ (n + 1) := hstep_eq
    )
end DeGiorgi
