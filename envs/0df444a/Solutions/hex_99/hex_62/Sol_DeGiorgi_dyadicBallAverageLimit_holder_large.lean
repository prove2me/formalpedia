-- Prove2me | solution 1 for DeGiorgi.dyadicBallAverageLimit_holder_large
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:32:29.33113+00:00
-- url     : https://prove2.me/submissions/1f18231e-da9c-4e66-ad82-5f93d82c5b95

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
import Theorems.hex_c0.hex_be.Thm_DeGiorgi_HasCampanatoBound_nonneg
import Theorems.hex_fd.hex_a2.Thm_DeGiorgi_ball_subset_ball_of_mem_ball_half
import Theorems.hex_38.hex_f1.Thm_DeGiorgi_dyadicBallAverage_tail_le
import Theorems.hex_48.hex_cf.Thm_DeGiorgi_abs_halfSubballAverage_sub_ballAverage_le_campanato

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x₀ : E} {R α C_camp : ℝ}
    (hα : 0 < α) (hα_le : α ≤ 1) (hR : 0 < R)
    (hcamp : HasCampanatoBound u x₀ R α C_camp)
    {x y : E}
    (hx : x ∈ Metric.ball x₀ (R / 2))
    (hy : y ∈ Metric.ball x₀ (R / 2))
    (hlarge : R / 2 ≤ ‖x - y‖) :
    |dyadicBallAverageLimit u x (R / 2) - dyadicBallAverageLimit u y (R / 2)|
      ≤ C_campanato_holder d α * C_camp * ‖x - y‖ ^ α := by
  let outer : Set E := Metric.ball x₀ R
  let ρ : ℝ := R / 2
  let q : ℝ := (2 : ℝ) ^ (-α)
  let invDen : ℝ := (1 - q)⁻¹
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρR : ρ ≤ R := by
    dsimp [ρ]
    linarith
  have hC_nonneg : 0 ≤ C_camp := hcamp.nonneg hα hR
  have hq_lt : q < 1 := by
    dsimp [q]
    rw [Real.rpow_neg (by positivity)]
    have h2a : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    exact inv_lt_one_of_one_lt₀ h2a
  have hden_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hinvDen_nonneg : 0 ≤ invDen := by
    dsimp [invDen]
    positivity
  have h2a_le : (2 : ℝ) ^ α ≤ 2 := by
    simpa using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) hα_le)
  have hq_ge_half : (1 / 2 : ℝ) ≤ q := by
    dsimp [q]
    rw [Real.rpow_neg (by positivity)]
    have h2a_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    simpa [one_div] using (one_div_le_one_div_of_le h2a_pos h2a_le)
  have hinvDen_ge_two : (2 : ℝ) ≤ invDen := by
    dsimp [invDen]
    have hden_half : 1 - q ≤ (1 / 2 : ℝ) := by linarith
    have hinv := one_div_le_one_div_of_le hden_pos hden_half
    simpa using hinv
  have hsubx : Metric.ball x ρ ⊆ outer :=
    ball_subset_ball_of_mem_ball_half hx hρ.le le_rfl
  have hsuby : Metric.ball y ρ ⊆ outer :=
    ball_subset_ball_of_mem_ball_half hy hρ.le le_rfl
  let K1 : ℝ := (2 : ℝ) ^ (d + 1) * invDen * C_camp * ‖x - y‖ ^ α
  let ax0 : ℝ := dyadicBallAverage u x ρ 0
  let ay0 : ℝ := dyadicBallAverage u y ρ 0
  let lx : ℝ := dyadicBallAverageLimit u x ρ
  let ly : ℝ := dyadicBallAverageLimit u y ρ
  let m0 : ℝ := ⨍ z in outer, u z ∂volume
  have hρpow_le :
      ρ ^ α ≤ ‖x - y‖ ^ α :=
    Real.rpow_le_rpow hρ.le hlarge hα.le
  have hR_le_two_norm : R ≤ 2 * ‖x - y‖ := by
    have hlarge' : R / 2 ≤ ‖x - y‖ := by simpa [ρ] using hlarge
    linarith
  have hRpow_le_two :
      R ^ α ≤ 2 * ‖x - y‖ ^ α := by
    calc
      R ^ α ≤ (2 * ‖x - y‖) ^ α := by
        exact Real.rpow_le_rpow hR.le hR_le_two_norm hα.le
      _ = (2 : ℝ) ^ α * ‖x - y‖ ^ α := by
          rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
      _ ≤ 2 * ‖x - y‖ ^ α := by
          exact mul_le_mul_of_nonneg_right h2a_le
            (Real.rpow_nonneg (norm_nonneg _) _)
  have hscaleTail :
      (2 : ℝ) ^ d * invDen * C_camp * ρ ^ α ≤ K1 := by
    have hpow_le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (d + 1) := by
      rw [pow_succ']
      nlinarith [show 0 ≤ (2 : ℝ) ^ d by positivity]
    dsimp [K1]
    calc
      (2 : ℝ) ^ d * invDen * C_camp * ρ ^ α
          ≤ (2 : ℝ) ^ d * invDen * C_camp * ‖x - y‖ ^ α := by
              gcongr
      _ ≤ (2 : ℝ) ^ (d + 1) * invDen * C_camp * ‖x - y‖ ^ α := by
              have hfac_nonneg : 0 ≤ invDen * C_camp * ‖x - y‖ ^ α := by positivity
              calc
                (2 : ℝ) ^ d * invDen * C_camp * ‖x - y‖ ^ α
                    = (2 : ℝ) ^ d * (invDen * C_camp * ‖x - y‖ ^ α) := by ring
                _ ≤ (2 : ℝ) ^ (d + 1) * (invDen * C_camp * ‖x - y‖ ^ α) := by
                    exact mul_le_mul_of_nonneg_right hpow_le hfac_nonneg
                _ = (2 : ℝ) ^ (d + 1) * invDen * C_camp * ‖x - y‖ ^ α := by ring
  have htailx :
      dist ax0 lx ≤ (2 : ℝ) ^ d * invDen * C_camp * ρ ^ α := by
    simpa [ax0, lx, invDen, q, dyadicBallAverage, div_eq_mul_inv,
      mul_assoc, mul_left_comm, mul_comm] using
      (dyadicBallAverage_tail_le hα hcamp hρ hρR hsubx 0)
  have htaily :
      dist ay0 ly ≤ (2 : ℝ) ^ d * invDen * C_camp * ρ ^ α := by
    simpa [ay0, ly, invDen, q, dyadicBallAverage, div_eq_mul_inv,
      mul_assoc, mul_left_comm, mul_comm] using
      (dyadicBallAverage_tail_le hα hcamp hρ hρR hsuby 0)
  have htailxK : dist ax0 lx ≤ K1 := by
    exact htailx.trans hscaleTail
  have htailyK : dist ay0 ly ≤ K1 := by
    exact htaily.trans hscaleTail
  have havgx :
      |ax0 - m0| ≤ (2 : ℝ) ^ d * C_camp * R ^ α := by
    simpa [ax0, m0, dyadicBallAverage, ρ] using
      (abs_halfSubballAverage_sub_ballAverage_le_campanato hR hcamp hsubx)
  have havgy :
      |m0 - ay0| ≤ (2 : ℝ) ^ d * C_camp * R ^ α := by
    have htmp := abs_halfSubballAverage_sub_ballAverage_le_campanato hR hcamp hsuby
    simpa [ay0, m0, dyadicBallAverage, ρ, abs_sub_comm] using htmp
  have hscaleOuter :
      (2 : ℝ) ^ d * C_camp * R ^ α ≤ K1 := by
    have hone_le_invDen : (1 : ℝ) ≤ invDen := by linarith
    have hbase_nonneg : 0 ≤ C_camp * ‖x - y‖ ^ α := by positivity
    have hC_mul :
        C_camp * ‖x - y‖ ^ α ≤ invDen * C_camp * ‖x - y‖ ^ α := by
      simpa [one_mul, mul_assoc] using
        (mul_le_mul_of_nonneg_right hone_le_invDen hbase_nonneg)
    dsimp [K1]
    calc
      (2 : ℝ) ^ d * C_camp * R ^ α
          ≤ (2 : ℝ) ^ d * C_camp * (2 * ‖x - y‖ ^ α) := by
              gcongr
      _ = (2 : ℝ) ^ (d + 1) * C_camp * ‖x - y‖ ^ α := by
          rw [pow_succ']
          ring
      _ ≤ (2 : ℝ) ^ (d + 1) * (invDen * C_camp * ‖x - y‖ ^ α) := by
              calc
                (2 : ℝ) ^ (d + 1) * C_camp * ‖x - y‖ ^ α
                    = (2 : ℝ) ^ (d + 1) * (C_camp * ‖x - y‖ ^ α) := by ring
                _ ≤ (2 : ℝ) ^ (d + 1) * (invDen * C_camp * ‖x - y‖ ^ α) := by
                    exact mul_le_mul_of_nonneg_left hC_mul (by positivity)
      _ = (2 : ℝ) ^ (d + 1) * invDen * C_camp * ‖x - y‖ ^ α := by
          ring
  have havgxK : |ax0 - m0| ≤ K1 := by
    exact havgx.trans hscaleOuter
  have havgyK : |m0 - ay0| ≤ K1 := by
    exact havgy.trans hscaleOuter
  have htri :
      dist lx ly ≤ dist lx ax0 + dist ax0 m0 + dist m0 ay0 + dist ay0 ly := by
    calc
      dist lx ly ≤ dist lx ax0 + dist ax0 ly := dist_triangle _ _ _
      _ ≤ dist lx ax0 + (dist ax0 m0 + dist m0 ly) := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ dist lx ax0 + (dist ax0 m0 + (dist m0 ay0 + dist ay0 ly)) := by
          gcongr
          exact dist_triangle _ _ _
      _ = dist lx ax0 + dist ax0 m0 + dist m0 ay0 + dist ay0 ly := by ring
  have hlxax0 : dist lx ax0 ≤ K1 := by
    simpa [dist_comm] using htailxK
  have hax0m0 : dist ax0 m0 ≤ K1 := by
    simpa [Real.dist_eq] using havgxK
  have hm0ay0 : dist m0 ay0 ≤ K1 := by
    simpa [Real.dist_eq] using havgyK
  have hsumK :
      dist lx ax0 + dist ax0 m0 + dist m0 ay0 + dist ay0 ly ≤ K1 + K1 + K1 + K1 := by
    exact add_le_add (add_le_add (add_le_add hlxax0 hax0m0) hm0ay0) htailyK
  calc
    |dyadicBallAverageLimit u x (R / 2) - dyadicBallAverageLimit u y (R / 2)|
        = |lx - ly| := by simp [lx, ly, ρ]
    _ ≤ K1 + K1 + K1 + K1 := by
        calc
          |lx - ly| = dist lx ly := by rw [Real.dist_eq]
          _ ≤ dist lx ax0 + dist ax0 m0 + dist m0 ay0 + dist ay0 ly := htri
          _ ≤ K1 + K1 + K1 + K1 := hsumK
    _ = C_campanato_holder d α * C_camp * ‖x - y‖ ^ α := by
        dsimp [K1, C_campanato_holder, invDen, q]
        ring
end DeGiorgi
