-- Prove2me | solution 1 for DeGiorgi.supersolution_geometric_majorant_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:20:57.506804+00:00
-- url     : https://prove2.me/submissions/7332fccd-fa66-42c0-a35e-9b1c441d6a29

import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
import Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
import Theorems.hex_95.hex_33.Thm_DeGiorgi_superStepConstInv_le
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_51.hex_a4.Thm_DeGiorgi_inv_moserExponentSeq
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_81.hex_b1.Thm_DeGiorgi_moserChi_pos
import Theorems.hex_15.hex_41.Thm_DeGiorgi_moserDecayRatio_lt_one
import Theorems.hex_db.hex_5f.Thm_DeGiorgi_moserDecayRatio_nonneg
import Theorems.hex_4d.hex_f9.Thm_DeGiorgi_moserDecayRatio_sum_le_half_dim
import Theorems.hex_f6.hex_3e.Thm_DeGiorgi_moserDecayRatio_weighted_sum_le_tsum
import Theorems.hex_33.hex_1f.Thm_DeGiorgi_one_le_C_MoserAnchor
import Theorems.hex_d2.hex_c1.Thm_DeGiorgi_one_le_moserChi
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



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
    {p₀ : ℝ} (hp₀ : 0 < p₀) (n : ℕ) :
    ∏ i ∈ Finset.range n, superStepConstInv (d := d) A p₀ i ≤
      (C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 + 1) ^ ((d : ℝ) / 2)) ^
        (1 / p₀) := by
  let q := moserDecayRatio d
  let K₀ : ℝ := 16 * C_MoserAnchor d
  let L : ℝ := A.1.Λ * p₀ ^ 2 + 1
  let K : ℝ := K₀ * L
  let CC : ℝ := 4 * moserChi d ^ 2
  let S : ℝ := Finset.sum (Finset.range n) (fun i => q ^ i)
  let T : ℝ := Finset.sum (Finset.range n) (fun i => (i : ℝ) * q ^ i)
  have hq_nonneg : 0 ≤ q := by
    simpa [q] using moserDecayRatio_nonneg (d := d) hd
  have hq_lt_one : q < 1 := by
    simpa [q] using moserDecayRatio_lt_one (d := d) hd
  have hS_le : S ≤ (d : ℝ) / 2 := by
    simpa [q, S] using moserDecayRatio_sum_le_half_dim (d := d) hd n
  have hT_le : T ≤ ∑' i : ℕ, (i : ℝ) * q ^ i := by
    simpa [q, T] using moserDecayRatio_weighted_sum_le_tsum (d := d) hd n
  have hK₀_ge_one : 1 ≤ K₀ := by
    dsimp [K₀]
    nlinarith [one_le_C_MoserAnchor (d := d)]
  have hK₀_nonneg : 0 ≤ K₀ := by
    linarith
  have hL_ge_one : 1 ≤ L := by
    dsimp [L]
    nlinarith [A.1.Λ_nonneg, sq_nonneg p₀]
  have hL_nonneg : 0 ≤ L := by
    linarith
  have hK_pos : 0 < K := by
    dsimp [K]
    exact mul_pos (lt_of_lt_of_le zero_lt_one hK₀_ge_one) (by positivity)
  have hK_nonneg : 0 ≤ K := hK_pos.le
  have hCC_pos : 0 < CC := by
    dsimp [CC]
    exact mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos (moserChi_pos (d := d) hd))
  have hCC_nonneg : 0 ≤ CC := hCC_pos.le
  have hstep_le : ∀ i, i ∈ Finset.range n →
      superStepConstInv (d := d) A p₀ i ≤ (K * CC ^ i) ^
        (1 / moserExponentSeq d p₀ i) := by
    intro i _
    simpa [K, K₀, L, CC] using superStepConstInv_le (d := d) hd A hp₀ i
  -- Each step is nonneg
  have hstep_nonneg : ∀ i, i ∈ Finset.range n →
      0 ≤ superStepConstInv (d := d) A p₀ i := by
    intro i _
    dsimp [superStepConstInv]
    apply Real.rpow_nonneg
    apply mul_nonneg
    · exact div_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1) (one_le_C_MoserAnchor (d := d))) (sq_nonneg _)
    · nlinarith [A.1.Λ_nonneg, sq_nonneg (moserExponentSeq d p₀ i / (1 + moserExponentSeq d p₀ i))]
  have hprod_le :
      ∏ i ∈ Finset.range n, superStepConstInv (d := d) A p₀ i ≤
        ∏ i ∈ Finset.range n, (K * CC ^ i) ^
          (1 / moserExponentSeq d p₀ i) :=
    Finset.prod_le_prod hstep_nonneg hstep_le
  have hprod_eval :
      ∀ m : ℕ,
        ∏ i ∈ Finset.range m, (K * CC ^ i) ^
            (1 / moserExponentSeq d p₀ i) =
          (K ^ (Finset.sum (Finset.range m) (fun i => q ^ i)) *
            CC ^ (Finset.sum (Finset.range m) (fun i => (i : ℝ) * q ^ i))) ^
            (1 / p₀) := by
    intro m
    induction m with
    | zero =>
        simp
    | succ m ihm =>
        let Sₘ : ℝ := Finset.sum (Finset.range m) (fun i => q ^ i)
        let Tₘ : ℝ := Finset.sum (Finset.range m) (fun i => (i : ℝ) * q ^ i)
        have hinv :
            1 / moserExponentSeq d p₀ m = q ^ m / p₀ := by
          simpa [q] using inv_moserExponentSeq (d := d) hd hp₀ m
        have hdiv_eq :
            1 / moserExponentSeq d p₀ m = q ^ m * (1 / p₀) := by
          rw [hinv]
          ring
        rw [Finset.prod_range_succ, ihm, hdiv_eq]
        have hKC_nonneg : 0 ≤ K * CC ^ m := by
          exact mul_nonneg hK_nonneg (pow_nonneg hCC_nonneg m)
        rw [Real.rpow_mul hKC_nonneg]
        rw [Real.mul_rpow hK_nonneg (pow_nonneg hCC_nonneg m)]
        have hCC_pow :
            ((CC ^ m : ℝ)) ^ (q ^ m) = CC ^ ((m : ℝ) * q ^ m) := by
          rw [show ((CC ^ m : ℝ)) = CC ^ (m : ℝ) by rw [Real.rpow_natCast]]
          rw [← Real.rpow_mul hCC_nonneg]
        rw [hCC_pow]
        have hfront_nonneg :
            0 ≤ K ^ (q ^ m) * CC ^ ((m : ℝ) * q ^ m) := by
          exact mul_nonneg (Real.rpow_nonneg hK_nonneg _) (Real.rpow_nonneg hCC_nonneg _)
        have hback_nonneg :
            0 ≤ K ^ Sₘ * CC ^ Tₘ := by
          exact mul_nonneg (Real.rpow_nonneg hK_nonneg _) (Real.rpow_nonneg hCC_nonneg _)
        rw [mul_comm, ← Real.mul_rpow hfront_nonneg hback_nonneg]
        congr 1
        calc
          (K ^ (q ^ m) * CC ^ ((m : ℝ) * q ^ m)) * (K ^ Sₘ * CC ^ Tₘ)
              = (K ^ (q ^ m) * K ^ Sₘ) * (CC ^ ((m : ℝ) * q ^ m) * CC ^ Tₘ) := by
                  ring
          _ = K ^ (q ^ m + Sₘ) * CC ^ (((m : ℝ) * q ^ m) + Tₘ) := by
                rw [← Real.rpow_add hK_pos, ← Real.rpow_add hCC_pos]
          _ =
              K ^ (Finset.sum (Finset.range (m + 1)) (fun i => q ^ i)) *
                CC ^ (Finset.sum (Finset.range (m + 1))
                  (fun i => (i : ℝ) * q ^ i)) := by
                simp [Sₘ, Tₘ, Finset.sum_range_succ, add_comm]
  have hK_pow_eq :
      K ^ S = K₀ ^ S * L ^ S := by
    rw [show K = K₀ * L by rfl, Real.mul_rpow hK₀_nonneg hL_nonneg]
  have hK₀_pow_le : K₀ ^ S ≤ K₀ ^ ((d : ℝ) / 2) := by
    exact Real.rpow_le_rpow_of_exponent_le hK₀_ge_one hS_le
  have hL_pow_le : L ^ S ≤ L ^ ((d : ℝ) / 2) := by
    exact Real.rpow_le_rpow_of_exponent_le hL_ge_one hS_le
  have hK_le :
      K ^ S ≤ K₀ ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2) := by
    rw [hK_pow_eq]
    exact mul_le_mul hK₀_pow_le hL_pow_le
      (Real.rpow_nonneg hL_nonneg _) (Real.rpow_nonneg hK₀_nonneg _)
  have h4_le :
      (4 : ℝ) ^ T ≤ 4 ^ (∑' i : ℕ, (i : ℝ) * q ^ i) := by
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hT_le
  have hchi_sq_ge_one : 1 ≤ moserChi d ^ 2 := by
    exact one_le_pow₀ (one_le_moserChi (d := d) hd)
  have hchi_le :
      (moserChi d ^ 2) ^ T ≤ (moserChi d ^ 2) ^ (∑' i : ℕ, (i : ℝ) * q ^ i) := by
    exact Real.rpow_le_rpow_of_exponent_le hchi_sq_ge_one hT_le
  have hCC_le :
      CC ^ T ≤
        4 ^ (∑' i : ℕ, (i : ℝ) * q ^ i) *
          (moserChi d ^ 2) ^ (∑' i : ℕ, (i : ℝ) * q ^ i) := by
    calc
      CC ^ T = (4 : ℝ) ^ T * (moserChi d ^ 2) ^ T := by
        rw [show CC = 4 * (moserChi d ^ 2) by simp [CC]]
        rw [Real.mul_rpow (by positivity) (sq_nonneg _)]
      _ ≤ 4 ^ (∑' i : ℕ, (i : ℝ) * q ^ i) *
            (moserChi d ^ 2) ^ (∑' i : ℕ, (i : ℝ) * q ^ i) := by
          exact mul_le_mul h4_le hchi_le
            (Real.rpow_nonneg (sq_nonneg _) _)
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
  have hK₀_pow_le_big :
      K₀ ^ ((d : ℝ) / 2) ≤ ((32 : ℝ) * C_MoserAnchor d) ^ ((d : ℝ) / 2) := by
    exact Real.rpow_le_rpow
      hK₀_nonneg
      (by
        dsimp [K₀]
        nlinarith [one_le_C_MoserAnchor (d := d)])
      (by positivity)
  have hCMoser_le :
      K₀ ^ ((d : ℝ) / 2) * 4 ^ (∑' i : ℕ, (i : ℝ) * q ^ i) ≤ C_Moser d := by
    have hbase :
        K₀ ^ ((d : ℝ) / 2) * 4 ^ (∑' i : ℕ, (i : ℝ) * q ^ i) ≤
          ((32 : ℝ) * C_MoserAnchor d) ^ ((d : ℝ) / 2) *
            4 ^ (∑' i : ℕ, (i : ℝ) * q ^ i) := by
      exact mul_le_mul_of_nonneg_right hK₀_pow_le_big
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
    have hmax :
        ((32 : ℝ) * C_MoserAnchor d) ^ ((d : ℝ) / 2) *
            4 ^ (∑' i : ℕ, (i : ℝ) * q ^ i) ≤
          C_Moser d := by
      dsimp [C_Moser, q]
      split_ifs with hlt
      · exact
          le_max_right (C_MoserAnchor d)
            (((32 : ℝ) * C_MoserAnchor d) ^ ((d : ℝ) / 2) *
              4 ^ (∑' i : ℕ, (i : ℝ) * moserDecayRatio d ^ i))
      · exact False.elim (hlt hd)
    exact hbase.trans hmax
  have hCweak_eq :
      C_Moser d * (moserChi d ^ 2) ^ (∑' i : ℕ, (i : ℝ) * q ^ i) =
        C_weakHarnack0 d := by
    simp [C_weakHarnack0, hd, q]
  have hbody_le :
      K ^ S * CC ^ T ≤
        C_weakHarnack0 d * L ^ ((d : ℝ) / 2) := by
    have hCC_target_nonneg :
        0 ≤ 4 ^ (∑' i : ℕ, (i : ℝ) * q ^ i) *
            (moserChi d ^ 2) ^ (∑' i : ℕ, (i : ℝ) * q ^ i) := by
      exact mul_nonneg
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
        (Real.rpow_nonneg (sq_nonneg _) _)
    have hK_target_nonneg :
        0 ≤ K₀ ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2) := by
      exact mul_nonneg (Real.rpow_nonneg hK₀_nonneg _) (Real.rpow_nonneg hL_nonneg _)
    calc
      K ^ S * CC ^ T
          ≤ (K₀ ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2)) *
              (4 ^ (∑' i : ℕ, (i : ℝ) * q ^ i) *
                (moserChi d ^ 2) ^ (∑' i : ℕ, (i : ℝ) * q ^ i)) := by
            exact mul_le_mul hK_le hCC_le
              (Real.rpow_nonneg hCC_nonneg _)
              hK_target_nonneg
      _ = (K₀ ^ ((d : ℝ) / 2) * 4 ^ (∑' i : ℕ, (i : ℝ) * q ^ i)) *
            ((moserChi d ^ 2) ^ (∑' i : ℕ, (i : ℝ) * q ^ i) * L ^ ((d : ℝ) / 2)) := by
              ring
      _ ≤ C_Moser d *
            ((moserChi d ^ 2) ^ (∑' i : ℕ, (i : ℝ) * q ^ i) * L ^ ((d : ℝ) / 2)) := by
              exact mul_le_mul_of_nonneg_right hCMoser_le
                (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (Real.rpow_nonneg hL_nonneg _))
      _ = C_weakHarnack0 d * L ^ ((d : ℝ) / 2) := by
            rw [← hCweak_eq]
            ring
  calc
    ∏ i ∈ Finset.range n, superStepConstInv (d := d) A p₀ i
        ≤ ∏ i ∈ Finset.range n, (K * CC ^ i) ^ (1 / moserExponentSeq d p₀ i) := hprod_le
    _ = (K ^ S * CC ^ T) ^ (1 / p₀) := by
          simpa [q, S, T] using hprod_eval n
    _ ≤ (C_weakHarnack0 d * L ^ ((d : ℝ) / 2)) ^ (1 / p₀) := by
          exact Real.rpow_le_rpow
            (mul_nonneg (Real.rpow_nonneg hK_nonneg _) (Real.rpow_nonneg hCC_nonneg _))
            hbody_le (by positivity)
    _ = (C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 + 1) ^ ((d : ℝ) / 2)) ^ (1 / p₀) := by
          simp [L]
end DeGiorgi
