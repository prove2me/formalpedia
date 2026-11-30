-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm.chartQ_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:26:01.190752+00:00
-- url     : https://prove2.me/submissions/a8ac6a1d-1f42-4734-9507-b79a4ca6e015

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_be.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIntPreimageOfOrthogonalKernelStatement
import Definitions.hex_a5.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLatticeStatement
import Definitions.hex_f4.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartQContinuousAtAndLocalSolution
import Theorems.hex_93.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_tendsto_minv
import Theorems.hex_70.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_M_det_centre
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
local notation "κ[" R "]" => Matrix.map R (fun x : ℝ => (x : ℂ))
variable {n a g : ℕ} {Λ : Type} [AddCommGroup Λ] {L : Flat.LogPeriods n a g Λ}
  {bas : Module.Basis (Fin g ⊕ Fin g) ℤ Λ} {A T0 : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ}
  {B : Fin a → Matrix (Fin g) (Fin g) ℤ} {c ρ : ℝ} {Pr : Matrix (Fin g) (Fin g) ℝ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
theorem _root_.solution (hC : IsChart L bas A T0 B c ρ) (hK : IsKerProj (∑ j, B j) Pr) :
    ContinuousAt (chartQ Pr A T0) 0 := by
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := Metric.mem_ball_self one_pos
  have hA : Tendsto A (𝓝 0) (𝓝 (A 0)) :=
    (hC.A_cont.continuousAt (Metric.isOpen_ball.mem_nhds h0)).tendsto
  have hT : Tendsto T0 (𝓝 0) (𝓝 (T0 0)) :=
    (hC.T_cont.continuousAt (Metric.isOpen_ball.mem_nhds h0)).tendsto
  have hY : Tendsto (fun z => (T0 z).map Complex.im) (𝓝 0) (𝓝 ((T0 0).map Complex.im)) :=
    ((continuous_id.matrix_map Complex.continuous_im).tendsto _).comp hT
  have hMt : Tendsto (fun z => Pr * (T0 z).map Complex.im * Pr + (1 - Pr)) (𝓝 0)
      (𝓝 (Pr * (T0 0).map Complex.im * Pr + (1 - Pr))) :=
    ((tendsto_const_nhds.mul hY).mul tendsto_const_nhds).add tendsto_const_nhds
  have hG : Tendsto (fun z => compInv Pr ((T0 z).map Complex.im)) (𝓝 0)
      (𝓝 (compInv Pr ((T0 0).map Complex.im))) :=
    (tendsto_const_nhds.mul (tendsto_minv hMt (M_det_centre hC hK))).mul tendsto_const_nhds
  have hGc : Tendsto (fun z => κ[compInv Pr ((T0 z).map Complex.im)]) (𝓝 0)
      (𝓝 κ[compInv Pr ((T0 0).map Complex.im)]) :=
    ((continuous_id.matrix_map Complex.continuous_ofReal).tendsto _).comp hG
  have hA1 := tendsto_minv hA hC.A_det
  have hAH : Tendsto (fun z => (A z)ᴴ) (𝓝 0) (𝓝 (A 0)ᴴ) :=
    ((continuous_id.matrix_conjTranspose).tendsto _).comp hA
  have hA2 := tendsto_minv hAH (by rw [det_conjTranspose]; exact star_ne_zero.2 hC.A_det)
  exact (hA1.mul hGc).mul hA2
end GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
