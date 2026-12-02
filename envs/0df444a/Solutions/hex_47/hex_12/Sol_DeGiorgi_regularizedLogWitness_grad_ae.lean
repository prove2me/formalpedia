-- Prove2me | solution 1 for DeGiorgi.regularizedLogWitness_grad_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:26:45.976075+00:00
-- url     : https://prove2.me/submissions/f7330b87-0a74-4358-8627-5de29aa7fabe

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Definitions.hex_9e.hex_77.Def_DeGiorgi_Crossover_LocalIntegrability
import Definitions.hex_ee.hex_1b.Def_DeGiorgi_Oscillation
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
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


section
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
private lemma smoothLogApprox_deriv {ε : ℝ} (hε : 0 < ε) :
    ∀ t, 0 < t → deriv (smoothLogApprox hε) t = -(1 / (t + ε)) :=
  (Classical.choose_spec (exists_smooth_logApprox hε)).2.2.2.2
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Ω, 0 < u x)
    (hw_u : MemW1pWitness 2 u Ω)
    {ε : ℝ} (hε : 0 < ε) :
    let hw_v := regularizedLogWitness (Ω := Ω) hΩ hu_pos hw_u hε
    ∀ᵐ x ∂(volume.restrict Ω), ∀ i : Fin d,
      hw_v.weakGrad x i = -(1 / (u x + ε)) * hw_u.weakGrad x i := by
  intro hw_v
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  intro i
  have hux : 0 < u x := hu_pos x hx
  subst hw_v
  calc
    (regularizedLogWitness (Ω := Ω) hΩ hu_pos hw_u hε).weakGrad x i =
        deriv (smoothLogApprox hε) (u x) * hw_u.weakGrad x i := by
      unfold regularizedLogWitness
      simp [comp_smooth_bounded_witness]
    _ = -(1 / (u x + ε)) * hw_u.weakGrad x i := by
      rw [smoothLogApprox_deriv hε (u x) hux]
end DeGiorgi
