-- Prove2me | solution 1 for DeGiorgi.essInf_comp_measurableEmbedding_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:46:02.250174+00:00
-- url     : https://prove2.me/submissions/d96a7663-f8f3-4478-95fe-ff66c5061227

import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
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
open MeasureTheory Filter Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {μ : Measure E} {f : E → E} (hf : MeasurableEmbedding f)
    {g : E → ℝ} (_hg : Measurable g) :
    essInf (g ∘ f) μ = essInf g (Measure.map f μ) := by
  rw [essInf_eq_sSup, essInf_eq_sSup]
  congr 1
  ext a
  change (μ {x | (g ∘ f) x < a} = 0) ↔ ((Measure.map f μ) {x | g x < a} = 0)
  rw [hf.map_apply μ {x | g x < a}]
  simp [Function.comp]
end DeGiorgi
