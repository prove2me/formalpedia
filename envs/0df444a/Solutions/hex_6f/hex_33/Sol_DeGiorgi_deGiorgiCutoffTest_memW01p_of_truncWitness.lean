-- Prove2me | solution 1 for DeGiorgi.deGiorgiCutoffTest_memW01p_of_truncWitness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:16:30.122087+00:00
-- url     : https://prove2.me/submissions/fa38d258-6b08-49c4-8a54-06f368c3b76f

import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_31.hex_88.Def_DeGiorgi_WeakFormulation
import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Theorems.hex_75.hex_82.Thm_DeGiorgi_deGiorgiCutoffTestGeneral_hasCompactSupport
import Theorems.hex_00.hex_2b.Thm_DeGiorgi_deGiorgiCutoffTestGeneral_tsupport_subset
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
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
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u η : E → ℝ} {k : ℝ}
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (hη_comp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ω) :
    MemW01p 2 (deGiorgiCutoffTestGeneral η u k) Ω := by
  let hwη :=
    hw_trunc.mul_smooth_bounded hΩ hη
      (C₀ := C₀) (C₁ := C₁) hC₀ hC₁ hη_bound hη_grad_bound
  let hwηθ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u k) Ω :=
    hwη.mul_smooth_bounded hΩ hη
      (C₀ := C₀) (C₁ := C₁) hC₀ hC₁ hη_bound hη_grad_bound
  have hv_comp : HasCompactSupport (deGiorgiCutoffTestGeneral η u k) :=
    deGiorgiCutoffTestGeneral_hasCompactSupport hη_comp
  have hv_sub : tsupport (deGiorgiCutoffTestGeneral η u k) ⊆ Ω :=
    deGiorgiCutoffTestGeneral_tsupport_subset hη_sub
  have hwηθ_memW1p_real :
      MemW1p (ENNReal.ofReal 2) (deGiorgiCutoffTestGeneral η u k) Ω := by
    simpa using hwηθ.memW1p
  simpa using
    (memW01p_of_memW1p_of_tsupport_subset
      hΩ (by norm_num : (1 : ℝ) < 2) hwηθ_memW1p_real hv_comp hv_sub)
end DeGiorgi
