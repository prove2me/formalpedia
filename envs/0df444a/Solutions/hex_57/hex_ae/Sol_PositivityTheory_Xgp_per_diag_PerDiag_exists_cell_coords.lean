-- Prove2me | solution 1 for PositivityTheory.Xgp.per_diag.PerDiag.exists_cell_coords
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:17:31.707698+00:00
-- url     : https://prove2.me/submissions/f05f7251-3a65-4184-a9ad-c69fe6efb868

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
import Definitions.hex_11.hex_17.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell
import Definitions.hex_bd.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialLeviFormCellStatement
import Definitions.hex_8b.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LeviDiagonalOfIsPeriodChart
import Theorems.hex_95.hex_0a.Thm_GlobalTheory_T_flag_domain_unitary_triangular
import Theorems.hex_f6.hex_7d.Thm_PositivityTheory_Xgp_t_per_cell
import Theorems.hex_44.hex_99.Thm_PositivityTheory_Xgp_per_cell_an_cell
import Theorems.hex_af.hex_36.Thm_ReciprocityTheory_AnForm_P_cellMat_zero
import Theorems.hex_87.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_PB_PerDiag_inFlagDomain_base
import Theorems.hex_7c.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_PB_isOpen_inFlagDomain
import Theorems.hex_f8.hex_e7.Thm_PositivityTheory_Xgp_per_diag_PerDiag_plurRe_stepCorr
import Theorems.hex_fd.hex_d7.Thm_PositivityTheory_Xgp_per_diag_PerDiag_PlurRe_congr
import Theorems.hex_cd.hex_56.Thm_PositivityTheory_Xgp_per_diag_PerDiag_stepPot_unitary_mul
import Theorems.hex_0f.hex_b5.Thm_PositivityTheory_Xgp_per_diag_PerDiag_stepPot_mul_triangular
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
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.per_diag
open PositivityTheory.Xgp.per_diag.PerDiag
variable {e N : ℕ}
open Filter Topology Matrix ReciprocityTheory.AnForm.P
open GlobalTheory.CompanionTheory.Ar.PB
open PositivityTheory.Xgp.per_cell PositivityTheory.Xgp.per_diag.PerDiag

set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

variable {e N : ℕ}

theorem solution {j : ℕ} (hj : j ≤ N)
    (gc : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ)
    (z0 : Fin e → ℂ) (han : ∀ a b, AnalyticAt ℂ (fun w => gc w a b) z0)
    (hdom : ∀ᶠ w in 𝓝 z0, InFlagDomain N j (gc w)) :
    ∃ z : (Fin e → ℂ) → Pairs N → ℂ, AnalyticAt ℂ z z0 ∧ z z0 = 0 ∧
      (∀ i, PlurRe z0 fun w => stepPot N j i (gc w) - stepPot N j i (cellMat N (z w))) ∧
      ∀ v, fderiv ℂ z z0 v = 0 ↔
        ((gc z0)⁻¹ * Matrix.of fun a b => fderiv ℂ (fun w => gc w a b) z0 v).BlockTriangular id := by
  classical
  have h0 : InFlagDomain N j (gc z0) := hdom.self_of_nhds
  obtain ⟨u, b0, hu, hb0, hb0unit, hug0⟩ :=
    GlobalTheory.T.flag_domain_unitary_triangular N j hj (gc z0) h0
  let g : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ := fun w => u * gc w
  have hgan : ∀ a b, AnalyticAt ℂ (fun w => g w a b) z0 := by
    intro a b
    simp only [g, Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun c _ => analyticAt_const.fun_mul (han c b)
  have hgb : (g z0).BlockTriangular id := by
    change (u * gc z0).BlockTriangular id
    rw [hug0]
    exact hb0
  have hgu : IsUnit (g z0).det := by
    change IsUnit (u * gc z0).det
    rw [hug0]
    exact hb0unit
  obtain ⟨z, b, hz, hban, hz0, hfac, hder⟩ :=
    PositivityTheory.Xgp.t_per_cell e N g z0 hgan hgb hgu
  have hbbase := hfac.self_of_nhds
  have hdiag : ∀ a, b z0 a a ≠ 0 := by
    intro a ha
    have hd0 : (b z0).det = 0 := by
      rw [Matrix.det_of_isUpperTriangular hbbase.1]
      exact Finset.prod_eq_zero (Finset.mem_univ a) ha
    exact (isUnit_iff_ne_zero.mp hbbase.2.1) hd0
  have hcc : ContinuousAt (fun w => cellMat N (z w)) z0 := by
    apply continuousAt_pi.2
    intro a
    apply continuousAt_pi.2
    intro b
    exact ((an_cell a b (z z0)).comp hz).continuousAt
  have hcd0 : InFlagDomain N j (cellMat N (z z0)) := by
    rw [hz0, ReciprocityTheory.AnForm.P.cellMat_zero N]
    exact GlobalTheory.CompanionTheory.Ar.PB.PerDiag.inFlagDomain_base
  have hcdom : ∀ᶠ w in 𝓝 z0, InFlagDomain N j (cellMat N (z w)) :=
    hcc.tendsto.eventually ((isOpen_inFlagDomain N j).eventually_mem hcd0)
  refine ⟨z, hz, hz0, ?_, ?_⟩
  · intro i
    apply (plurRe_stepCorr (fun a => hban a a) hdiag j i).congr
    filter_upwards [hfac, hcdom] with w hw hcw
    have hp : stepPot N j i (gc w) =
        stepPot N j i (cellMat N (z w)) + stepCorr N j i (b w) := by
      calc
        _ = stepPot N j i (g w) := (stepPot_unitary_mul hu i (gc w)).symm
        _ = _ := by
          rw [hw.2.2]
          exact stepPot_mul_triangular hj hcw hw.1 hw.2.1 i
    linarith
  · intro v
    have hmat :
        Matrix.of (fun a b => fderiv ℂ (fun w => g w a b) z0 v) =
        u * Matrix.of (fun a b => fderiv ℂ (fun w => gc w a b) z0 v) := by
      ext a b
      have hD : HasFDerivAt (fun w => g w a b)
          (∑ c, u a c • fderiv ℂ (fun w => gc w c b) z0) z0 := by
        simpa only [g, Matrix.mul_apply] using
          (HasFDerivAt.fun_sum (u := Finset.univ) fun c _ =>
            (han c b).differentiableAt.hasFDerivAt.const_mul (u a c))
      rw [Matrix.of_apply, hD.fderiv, Matrix.mul_apply]
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, Matrix.of_apply]
    let D : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.of fun a b => fderiv ℂ (fun w => gc w a b) z0 v
    have hmul : g z0 * ((gc z0)⁻¹ * D) = u * D := by
      dsimp only [g]
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ h0.1]
    have hdv := hder v
    rw [hmat] at hdv
    change fderiv ℂ z z0 v = 0 ↔ ((g z0)⁻¹ * (u * D)).BlockTriangular id at hdv
    rw [← hmul, Matrix.nonsing_inv_mul_cancel_left _ _ hgu] at hdv
    exact hdv

#print axioms solution
