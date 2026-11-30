-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.PerDiag.levi_of_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:01:30.638293+00:00
-- url     : https://prove2.me/submissions/f5982e8e-7331-44ec-a03c-b6569b0a556f

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_07.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinorsStatement
import Definitions.hex_f8.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetComparableGramBoundStatement
import Definitions.hex_7a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramLogUnitaryTriangularInvarianceStatement
import Definitions.hex_56.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalBruhatCellAnalyticCoordinatesStatement
import Definitions.hex_bd.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialLeviFormCellStatement
import Definitions.hex_9a.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodChartPotentialLeviForm
import Theorems.hex_3e.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_PB_PerDiag_PlurRe_add
import Theorems.hex_71.hex_88.Thm_GlobalTheory_T_flag_potential_levi_form_cell
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GlobalTheory.CompanionTheory.Ar.PB.PerDiag
variable {e N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.PerDiag
theorem _root_.solution {j : ℕ} (hj : j ≤ N) (i : Fin N) {z0 : Fin e → ℂ} {f : (Fin e → ℂ) → ℝ}
    {z : (Fin e → ℂ) → Pairs N → ℂ} (hz : AnalyticAt ℂ z z0) (hz0 : z z0 = 0)
    (hf : PlurRe z0 fun w => f w - stepPot N j i (cellMat N (z w))) :
    ContDiffAt ℝ 2 f z0 ∧ ∀ v, levi f z0 v = ∑ p : Pairs N,
      if min (rel N j p.1.1) (rel N j p.1.2) ≤ (i : ℕ) ∧ (i : ℕ) < max (rel N j p.1.1) (rel N j p.1.2)
      then (1 / 2 : ℝ) * ‖fderiv ℂ z z0 v p‖ ^ 2 else 0 := by
  obtain ⟨H, hH, hev⟩ := hf
  let φ : (Pairs N → ℂ) → ℝ := fun y => stepPot N j i (cellMat N y)
  have hφ : ContDiffAt ℝ 2 φ 0 := (GlobalTheory.T.flag_potential_levi_form_cell N j hj i 0).1
  have hφ' : ContDiffAt ℝ 2 φ (z z0) := by rwa [hz0]
  have hzR : ContDiffAt ℝ 2 z z0 := (hz.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hc : ContDiffAt ℝ 2 (φ ∘ z) z0 := hφ'.comp z0 hzR
  have hHR : ContDiffAt ℝ 2 (fun w => (H w).re) z0 :=
    Complex.reCLM.contDiff.contDiffAt.comp z0 ((hH.restrictScalars (𝕜 := ℝ)).contDiffAt)
  have hfe : f =ᶠ[𝓝 z0] fun w => (φ ∘ z) w + 1 * (H w).re := by
    filter_upwards [hev] with w hw
    simp only [Function.comp_apply, φ, one_mul]
    linarith
  refine ⟨(hc.add (contDiffAt_const.mul hHR)).congr_of_eventuallyEq hfe, fun v => ?_⟩
  rw [levi_congr hfe v, levi_add_smul 1 hc hHR v, levi_comp v hz hφ', levi_re_analytic hH v, hz0,
    (GlobalTheory.T.flag_potential_levi_form_cell N j hj i (fderiv ℂ z z0 v)).2]
  simp [rel]
end GlobalTheory.CompanionTheory.Ar.PB.PerDiag
