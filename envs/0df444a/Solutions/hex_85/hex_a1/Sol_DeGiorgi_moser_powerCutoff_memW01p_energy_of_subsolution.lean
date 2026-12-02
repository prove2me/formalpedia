-- Prove2me | solution 1 for DeGiorgi.moser_powerCutoff_memW01p_energy_of_subsolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:58:26.171858+00:00
-- url     : https://prove2.me/submissions/d73223e5-749b-456b-a6e2-1d6d5bb66270

import Definitions.hex_41.hex_07.Def_DeGiorgi_MoserIteration_CutoffPrep_WitnessConstruction
import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
import Theorems.hex_de.hex_c8.Thm_DeGiorgi_moser_powerCutoff_memW1p_energy_of_subsolution_core
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_00.hex_5e.Thm_DeGiorgi_hasCompactSupport_of_tsupport_subset_ball
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_98.hex_20.Thm_DeGiorgi_memW01p_of_memW1p_of_tsupport_subset
import Theorems.hex_0d.hex_47.Thm_DeGiorgi_moserPowerCutoff_tsupport_subset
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
    {u η : E → ℝ} {p s Cη : ℝ}
    (hp : 1 < p)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hsub : IsSubsolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |max (u x) 0| ^ p)
        (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ hwv : MemW1pWitness 2 (moserPowerCutoff (d := d) η u p) (Metric.ball (0 : E) s),
      MemW01p 2 (moserPowerCutoff (d := d) η u p) (Metric.ball (0 : E) s) ∧
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (p - 1)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s, |max (u x) 0| ^ p ∂volume := by
  let Ω : Set E := Metric.ball (0 : E) s
  let v : E → ℝ := moserPowerCutoff (d := d) η u p
  have hv_support : tsupport v ⊆ Ω :=
    moserPowerCutoff_tsupport_subset (d := d) (u := u) (η := η) (p := p) hη_sub_ball
  obtain ⟨hwv, henergy⟩ :=
    moser_powerCutoff_memW1p_energy_of_subsolution_core
      (d := d) hd A (u := u) (η := η) (p := p) (s := s) (Cη := Cη)
      hp hs hs1 hsub hpInt hη hη_nonneg hη_bound hη_grad_bound hη_sub_ball
  have hv_compact : HasCompactSupport v :=
    hasCompactSupport_of_tsupport_subset_ball hv_support
  have hv_memW1p_real : MemW1p (ENNReal.ofReal (2 : ℝ)) v Ω := by
    simpa [Ω] using hwv.memW1p
  have hvW01_real : MemW01p (ENNReal.ofReal (2 : ℝ)) v Ω := by
    exact memW01p_of_memW1p_of_tsupport_subset
      (d := d) Metric.isOpen_ball (p := (2 : ℝ)) (by norm_num) hv_memW1p_real hv_compact hv_support
  have hvW01 : MemW01p 2 v Ω := by
    simpa [Ω] using hvW01_real
  exact ⟨hwv, hvW01, henergy⟩
end DeGiorgi
