-- Prove2me | solution 1 for DeGiorgi.exists_forward_iteration_depth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:17:58.262129+00:00
-- url     : https://prove2.me/submissions/f834671a-f5d7-4bdc-af22-bd791636f9ab

import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
import Definitions.hex_a6.hex_d1.Def_DeGiorgi_Supersolutions_ForwardIteration_Basics
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_81.hex_b1.Thm_DeGiorgi_moserChi_pos
import Theorems.hex_5a.hex_97.Thm_DeGiorgi_one_lt_moserChi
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
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    ∃ m : ℕ,
      let p₀ := q * (moserChi d)⁻¹ ^ m
      p₀ < p ∧ p ≤ moserChi d * p₀ := by
  let ρ : ℝ := (moserChi d)⁻¹
  have hρ_pos : 0 < ρ := inv_pos.mpr (moserChi_pos (d := d) hd)
  have hρ_lt_one : ρ < 1 := by
    simpa [ρ] using
      (one_div_lt_one_div_of_lt (a := (1 : ℝ)) (b := moserChi d)
        zero_lt_one (one_lt_moserChi (d := d) hd))
  have hpq_ratio_pos : 0 < p / q := div_pos hp (lt_trans hp hpq)
  have hpq_ratio_le : p / q ≤ 1 := by
    have hq_pos : 0 < q := lt_trans hp hpq
    exact (div_le_one hq_pos).2 hpq.le
  rcases exists_nat_pow_near_of_lt_one hpq_ratio_pos hpq_ratio_le hρ_pos hρ_lt_one with
    ⟨n, hn_lt, hn_le⟩
  refine ⟨n + 1, ?_⟩
  dsimp
  constructor
  · have hq_pos : 0 < q := lt_trans hp hpq
    have hmul := mul_lt_mul_of_pos_left hn_lt hq_pos
    simpa [ρ, div_eq_mul_inv, hq_pos.ne', mul_assoc, mul_left_comm, mul_comm] using hmul
  · have hq_pos : 0 < q := lt_trans hp hpq
    have hmul := mul_le_mul_of_nonneg_left hn_le hq_pos.le
    have hp_le_base : p ≤ q * ρ ^ n := by
      simpa [ρ, div_eq_mul_inv, hq_pos.ne', mul_assoc, mul_left_comm, mul_comm] using hmul
    have hχ_ne : moserChi d ≠ 0 := (moserChi_pos (d := d) hd).ne'
    calc
      p ≤ q * ρ ^ n := hp_le_base
      _ = moserChi d * (q * ρ ^ (n + 1)) := by
            dsimp [ρ]
            rw [pow_succ]
            field_simp [hχ_ne]
end DeGiorgi
