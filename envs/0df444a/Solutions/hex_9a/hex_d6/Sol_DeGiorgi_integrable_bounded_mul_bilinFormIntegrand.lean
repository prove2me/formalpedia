-- Prove2me | solution 1 for DeGiorgi.integrable_bounded_mul_bilinFormIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:17:31.595766+00:00
-- url     : https://prove2.me/submissions/b9ab772d-18f7-4570-bd32-e95d1f63782e

import Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
import Definitions.hex_af.hex_d9.Def_DeGiorgi_WeakFormulation_WeightedEstimates
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_d3.hex_a3.Thm_DeGiorgi_aestronglyMeasurable_bilinFormIntegrandOfCoeff
import Theorems.hex_3c.hex_fa.Thm_DeGiorgi_integrable_bilinFormIntegrandOfCoeff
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
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E}
    {u : E → ℝ} {f : E → ℝ} {C : ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω)
    (hf_meas : AEStronglyMeasurable f (volume.restrict Ω))
    (hf_bound : ∀ x, |f x| ≤ C) :
    Integrable (fun x => f x * bilinFormIntegrandOfCoeff A hu hu x) (volume.restrict Ω) := by
  have hbilin_int := integrable_bilinFormIntegrandOfCoeff A hu hu
  have hC_nonneg : 0 ≤ C := le_trans (abs_nonneg (f 0)) (hf_bound 0)
  -- Use: |f · g| ≤ C · |g|, and C · |g| is integrable since g is.
  apply Integrable.mono' ((hbilin_int.norm).const_mul C)
    (hf_meas.mul (aestronglyMeasurable_bilinFormIntegrandOfCoeff A hu hu))
  filter_upwards with x
  simp only [Pi.mul_apply, Real.norm_eq_abs]
  calc ‖f x * bilinFormIntegrandOfCoeff A hu hu x‖
      = |f x| * |bilinFormIntegrandOfCoeff A hu hu x| := by
        rw [Real.norm_eq_abs, abs_mul]
    _ ≤ C * |bilinFormIntegrandOfCoeff A hu hu x| :=
        mul_le_mul_of_nonneg_right (hf_bound x) (abs_nonneg _)
    _ = C * ‖bilinFormIntegrandOfCoeff A hu hu x‖ := by
        rw [Real.norm_eq_abs]
end DeGiorgi
