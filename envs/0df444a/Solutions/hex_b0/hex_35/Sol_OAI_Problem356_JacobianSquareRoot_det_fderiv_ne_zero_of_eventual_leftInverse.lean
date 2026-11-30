-- Prove2me | solution 1 for OAI.Problem356.JacobianSquareRoot.det_fderiv_ne_zero_of_eventual_leftInverse
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T22:14:30.609782+00:00
-- url     : https://prove2.me/submissions/dc1dd544-bbae-4237-9fdc-37a2464a8549

import Mathlib
import Definitions.hex_dd.hex_ab.Def_CoulombCounterexample
import Definitions.hex_aa.hex_91.Def_OAI_Analysis_CoulombTransport_AxisHessian
import Definitions.hex_96.hex_c1.Def_OAI_Analysis_CoulombTransport_BranchCoupling
import Definitions.hex_e4.hex_da.Def_OAI_Analysis_CoulombTransport_CoulombEstimates
import Definitions.hex_8c.hex_12.Def_OAI_Analysis_CoulombTransport_BranchSeparation
import Definitions.hex_b8.hex_24.Def_OAI_Analysis_CoulombTransport_GraphBridge
import Definitions.hex_a3.hex_dd.Def_OAI_Analysis_CoulombTransport_DualCertificate
import Definitions.hex_1f.hex_17.Def_OAI_Analysis_CoulombTransport_OptimalLocalization
import Definitions.hex_ad.hex_4e.Def_OAI_Analysis_CoulombTransport_Calibration
import Definitions.hex_9f.hex_44.Def_OAI_Analysis_CoulombTransport_CertificateAttainment
import Definitions.hex_f6.hex_b4.Def_OAI_Analysis_CoulombTransport_SplitMeasure
import Definitions.hex_e5.hex_a7.Def_OAI_Analysis_CoulombTransport_PartitionLabel
import Definitions.hex_17.hex_ab.Def_OAI_Analysis_CoulombTransport_CenterCertificate
import Definitions.hex_db.hex_bb.Def_OAI_Analysis_CoulombTransport_CommonBranches
import Definitions.hex_68.hex_ab.Def_OAI_Analysis_CoulombTransport_DensityMeasure
import Definitions.hex_2f.hex_09.Def_OAI_Analysis_CoulombTransport_ComponentPotential
import Definitions.hex_eb.hex_77.Def_OAI_Analysis_CoulombTransport_LocalImplicit
import Definitions.hex_ff.hex_6d.Def_OAI_Analysis_CoulombTransport_HessianCLM
import Definitions.hex_b3.hex_c9.Def_OAI_Analysis_CoulombTransport_CoulombCalculus
import Definitions.hex_3c.hex_86.Def_OAI_Analysis_CoulombTransport_StationaryEquation
import Definitions.hex_08.hex_ed.Def_OAI_Analysis_CoulombTransport_HessianMatrix
import Definitions.hex_83.hex_85.Def_OAI_Analysis_CoulombTransport_CoulombCoercivity
import Definitions.hex_1f.hex_26.Def_OAI_Analysis_CoulombTransport_LocalCertificate
import Definitions.hex_e6.hex_6d.Def_OAI_Analysis_CoulombTransport_StationaryMap
import Definitions.hex_f0.hex_45.Def_OAI_Analysis_CoulombTransport_LocalBranchMeasure
import Definitions.hex_10.hex_5e.Def_OAI_Analysis_CoulombTransport_SmoothPushforward
import Definitions.hex_1a.hex_fc.Def_OAI_Analysis_CoulombTransport_GluedCertificate
import Definitions.hex_b5.hex_64.Def_OAI_Analysis_CoulombTransport_GoodTypePermutation
import Definitions.hex_9c.hex_5d.Def_OAI_Analysis_CoulombTransport_IsometryTransport

open OAI OAI.Problem356
universe uIndex uE uD
open MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise


theorem solution
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → E} {x : E} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G (F x))
    (hGF : ∀ᶠ y in nhds x, G (F y) = y) : (fderiv ℝ F x).det ≠ 0 := by
  have hcomp : fderiv ℝ G (F x) ∘L fderiv ℝ F x = ContinuousLinearMap.id ℝ E := by
    have h1 : HasFDerivAt (G ∘ F) (fderiv ℝ G (F x) ∘L fderiv ℝ F x) x :=
      hG.hasFDerivAt.comp x hF.hasFDerivAt
    have h2 : HasFDerivAt (G ∘ F) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq hGF
    exact h1.unique h2
  by_cases hfin : FiniteDimensional ℝ E
  · intro h0
    have := congrArg (fun L : E →L[ℝ] E => (L : E →ₗ[ℝ] E)) hcomp
    have h3 := congrArg LinearMap.det this
    simp only [ContinuousLinearMap.coe_id, LinearMap.det_id] at h3
    have hc : ((fderiv ℝ G (F x) ∘L fderiv ℝ F x : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        ((fderiv ℝ G (F x) : E →ₗ[ℝ] E) ∘ₗ (fderiv ℝ F x : E →ₗ[ℝ] E)) := rfl
    rw [hc, LinearMap.det_comp] at h3
    rw [ContinuousLinearMap.det] at h0
    rw [h0, mul_zero] at h3
    exact zero_ne_one h3
  · rw [ContinuousLinearMap.det, LinearMap.det_eq_one_of_not_module_finite hfin]
    exact one_ne_zero

