-- Prove2me | solution 1 for DeGiorgi.bilinForm_ball_restrict_eq_zeroExtend
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:18:25.82961+00:00
-- url     : https://prove2.me/submissions/3070cfcd-6605-4263-8770-c4cee497e6fe

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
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
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
set_option maxHeartbeats 50000
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω)
    (A : EllipticCoeff d Ω)
    {c : E} {r : ℝ} (_hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ Ω)
    {u : E → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    {φ : E → ℝ}
    (hφ0 : MemH01 φ (Metric.ball c r))
    (hφ : MemW1pWitness 2 φ (Metric.ball c r)) :
    bilinFormOfCoeff (A.restrict (Metric.ball_subset_closedBall.trans hsub))
        (hu.restrict Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hsub)) hφ =
      bilinFormOfCoeff A hu (ballIndicatorWitnessOn (d := d) hΩ hφ0 hφ) := by
  let hφExt : MemW1pWitness 2 ((Metric.ball c r).indicator φ) Ω :=
    ballIndicatorWitnessOn (d := d) hΩ hφ0 hφ
  let A' : EllipticCoeff d (Metric.ball c r) :=
    A.restrict (Metric.ball_subset_closedBall.trans hsub)
  let hu' : MemW1pWitness 2 u (Metric.ball c r) :=
    hu.restrict Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hsub)
  let fsmall : E → ℝ := fun x => bilinFormIntegrandOfCoeff A' hu' hφ x
  have hball_sub : Metric.ball c r ⊆ Ω := by
    intro x hx
    exact hsub (Metric.mem_closedBall.2 (le_of_lt (Metric.mem_ball.1 hx)))
  have hEq_ae :
      (fun x => (Metric.ball c r).indicator fsmall x) =ᵐ[volume.restrict Ω]
        fun x => bilinFormIntegrandOfCoeff A hu hφExt x := by
    filter_upwards with x
    by_cases hx : x ∈ Metric.ball c r
    · have hgradφ : hφExt.weakGrad x = hφ.weakGrad x := by
        apply PiLp.ext
        intro i
        simp [hφExt, ballIndicatorWitnessOn_weakGrad_apply, hx]
      simp [A', hu', fsmall, hφExt, hgradφ, EllipticCoeff.restrict,
        MemW1pWitness.restrict, hx, bilinFormIntegrandOfCoeff]
    · have hgradφ : hφExt.weakGrad x = 0 := by
        apply PiLp.ext
        intro i
        simp [hφExt, ballIndicatorWitnessOn_weakGrad_apply, hx]
      simp [A', hu', fsmall, hφExt, hgradφ, EllipticCoeff.restrict,
        MemW1pWitness.restrict, hx, bilinFormIntegrandOfCoeff]
  calc
    bilinFormOfCoeff A' hu' hφ
      = ∫ x in Metric.ball c r, fsmall x ∂(volume.restrict Ω) := by
          simp [bilinFormOfCoeff, fsmall, Measure.restrict_restrict_of_subset hball_sub]
    _ = ∫ x, (Metric.ball c r).indicator fsmall x ∂(volume.restrict Ω) := by
          symm
          exact integral_indicator measurableSet_ball
    _ = ∫ x, bilinFormIntegrandOfCoeff A hu hφExt x ∂(volume.restrict Ω) := by
          exact integral_congr_ae hEq_ae
    _ = bilinFormOfCoeff A hu hφExt := by
          rfl
end DeGiorgi
