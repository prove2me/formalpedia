-- Prove2me | solution 1 for DeGiorgi.deGiorgi_preiter_to_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:26:37.912416+00:00
-- url     : https://prove2.me/submissions/3cd0b2f0-4b54-40b2-821e-88c4fae62bcd

import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Theorems.hex_a7.hex_99.Thm_DeGiorgi_deGiorgiRadius_gap
import Theorems.hex_06.hex_58.Thm_DeGiorgi_deGiorgiLevel_gap
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
namespace DeGiorgi
theorem _root_.solution
    {Aseq : ℕ → ℝ} {d : ℕ}
    {K lamStar : ℝ} (hLamStar : 0 < lamStar)
    (hpre :
      ∀ n,
        Aseq (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          Aseq n ^ (1 + 2 / (d : ℝ))) :
    ∀ n,
      Aseq (n + 1) ≤
        deGiorgiRecurrenceCoeff d K lamStar *
          deGiorgiRecurrenceBase d ^ n *
          Aseq n ^ (1 + 2 / (d : ℝ)) := by
  intro n
  have htwo_pos : 0 < (2 : ℝ) := by positivity
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_one]
    norm_num
  have hrad :
      (deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 =
        (2 : ℝ) ^ (-(2 * n + 6 : ℝ)) := by
    rw [deGiorgiRadius_gap, pow_two, ← pow_add]
    have hnat : n + 3 + (n + 3) = 2 * n + 6 := by omega
    rw [hnat, ← Real.rpow_natCast]
    rw [hhalf]
    rw [← Real.rpow_mul htwo_pos.le]
    rw [show (-(1 : ℝ)) * (((2 * n + 6 : ℕ) : ℝ)) = -(2 * (n : ℝ) + 6) by
      norm_num [Nat.cast_add, Nat.cast_mul]]
  have htail_rpow :
      ((1 / 2 : ℝ) ^ (n + 2)) ^ (4 / (d : ℝ)) =
        (2 : ℝ) ^ (-((n + 2 : ℝ) * (4 / (d : ℝ)))) := by
    rw [← Real.rpow_natCast]
    rw [hhalf]
    rw [show (((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2) by norm_num]
    calc
      (((2 : ℝ) ^ (-(1 : ℝ))) ^ ((n : ℝ) + 2)) ^ (4 / (d : ℝ))
          = ((2 : ℝ) ^ ((-(1 : ℝ)) * ((n : ℝ) + 2))) ^ (4 / (d : ℝ)) := by
              rw [← Real.rpow_mul htwo_pos.le]
      _ = (2 : ℝ) ^ (((-(1 : ℝ)) * ((n + 2 : ℝ))) * (4 / (d : ℝ))) := by
            rw [← Real.rpow_mul htwo_pos.le]
      _ = (2 : ℝ) ^ (-((n + 2 : ℝ) * (4 / (d : ℝ)))) := by
            congr 1
            ring
  have hlev :
      (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ)) =
        lamStar ^ (4 / (d : ℝ)) * (2 : ℝ) ^ (-((n + 2 : ℝ) * (4 / (d : ℝ)))) := by
    rw [deGiorgiLevel_gap]
    rw [Real.mul_rpow hLamStar.le (by positivity)]
    rw [htail_rpow]
  have hden :
      (deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
          (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ)) =
        lamStar ^ (4 / (d : ℝ)) *
          (2 : ℝ) ^ (-(6 + 8 / (d : ℝ) + n * (2 + 4 / (d : ℝ)))) := by
    rw [hrad, hlev]
    calc
      (2 : ℝ) ^ (-(2 * n + 6 : ℝ)) * (lamStar ^ (4 / (d : ℝ)) *
          (2 : ℝ) ^ (-((n + 2 : ℝ) * (4 / (d : ℝ)))))
          = lamStar ^ (4 / (d : ℝ)) *
              ((2 : ℝ) ^ (-(2 * n + 6 : ℝ)) *
                (2 : ℝ) ^ (-((n + 2 : ℝ) * (4 / (d : ℝ))))) := by
                ring
      _ = lamStar ^ (4 / (d : ℝ)) *
            (2 : ℝ) ^ (-(2 * n + 6 : ℝ) + -((n + 2 : ℝ) * (4 / (d : ℝ)))) := by
              rw [← Real.rpow_add htwo_pos]
      _ = lamStar ^ (4 / (d : ℝ)) *
            (2 : ℝ) ^ (-(6 + 8 / (d : ℝ) + n * (2 + 4 / (d : ℝ)))) := by
              congr 1
              ring_nf
  have hrec := hpre n
  calc
    Aseq (n + 1) ≤
      K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
        (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
        Aseq n ^ (1 + 2 / (d : ℝ)) := hrec
    _ =
      deGiorgiRecurrenceCoeff d K lamStar *
        deGiorgiRecurrenceBase d ^ n *
        Aseq n ^ (1 + 2 / (d : ℝ)) := by
      rw [hden]
      rw [deGiorgiRecurrenceCoeff, deGiorgiRecurrenceBase]
      rw [div_eq_mul_inv]
      rw [show (lamStar ^ (4 / (d : ℝ)) *
          (2 : ℝ) ^ (-(6 + 8 / (d : ℝ) + n * (2 + 4 / (d : ℝ)))))⁻¹ =
          ((2 : ℝ) ^ (-(6 + 8 / (d : ℝ) + n * (2 + 4 / (d : ℝ)))))⁻¹ *
            (lamStar ^ (4 / (d : ℝ)))⁻¹ by rw [_root_.mul_inv_rev]]
      rw [Real.rpow_neg htwo_pos.le, Real.rpow_neg hLamStar.le]
      simp only [inv_inv]
      have hsplitpow :
          (2 : ℝ) ^ (6 + 8 / (d : ℝ) + n * (2 + 4 / (d : ℝ))) =
            (2 : ℝ) ^ (6 + 8 / (d : ℝ)) * (2 : ℝ) ^ (n * (2 + 4 / (d : ℝ))) := by
        rw [← Real.rpow_add htwo_pos]
      rw [hsplitpow]
      rw [show n * (2 + 4 / (d : ℝ)) = (2 + 4 / (d : ℝ)) * n by ring]
      rw [Real.rpow_mul htwo_pos.le, Real.rpow_natCast]
      ac_rfl
end DeGiorgi
