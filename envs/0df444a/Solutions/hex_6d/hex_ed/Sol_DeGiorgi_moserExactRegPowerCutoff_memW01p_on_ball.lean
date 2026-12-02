-- Prove2me | solution 1 for DeGiorgi.moserExactRegPowerCutoff_memW01p_on_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:48:37.662697+00:00
-- url     : https://prove2.me/submissions/da4a6845-ca9a-4614-a1ad-c335a425dd82

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_00.hex_5e.Thm_DeGiorgi_hasCompactSupport_of_tsupport_subset_ball
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_98.hex_20.Thm_DeGiorgi_memW01p_of_memW1p_of_tsupport_subset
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
    {u η : E → ℝ} {ρ ε N p Cη : ℝ}
    (hρ1 : ρ < 1)
    (hε : 0 < ε) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) ρ) :
    MemW01p 2 (moserExactRegPowerCutoff η u ε N p) (Metric.ball (0 : E) ρ) := by
  let Ω : Set E := Metric.ball (0 : E) ρ
  let hwPowerBig :
      MemW1pWitness 2 (moserExactRegPowerCutoff η u ε N p) (Metric.ball (0 : E) 1) :=
    moserExactRegPowerCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (N := N) (p := p)
      (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound
  let hwPower : MemW1pWitness 2 (moserExactRegPowerCutoff η u ε N p) Ω :=
    hwPowerBig.restrict Metric.isOpen_ball (Metric.ball_subset_ball (le_of_lt hρ1))
  have hv_support : tsupport (moserExactRegPowerCutoff η u ε N p) ⊆ Ω := by
    exact (tsupport_mul_subset_left
      (f := η) (g := fun x => moserExactRegPow ε N p (max (u x) 0))).trans hη_sub_ball
  have hv_compact : HasCompactSupport (moserExactRegPowerCutoff η u ε N p) :=
    hasCompactSupport_of_tsupport_subset_ball hv_support
  have hv_memW01p : MemW01p (ENNReal.ofReal (2 : ℝ))
      (moserExactRegPowerCutoff η u ε N p) Ω :=
    memW01p_of_memW1p_of_tsupport_subset Metric.isOpen_ball (by norm_num : (1 : ℝ) < 2)
      (by simpa [Ω] using hwPower.memW1p) hv_compact hv_support
  simpa [Ω] using hv_memW01p
end DeGiorgi
