-- Prove2me | solution 1 for GlobalTheory.FrobStick.frobenius_stickelberger_padic_determinant_formula
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:55:33.522126+00:00
-- url     : https://prove2.me/submissions/3d058bfc-7b1a-4d8d-895e-c26d397413fe

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_f3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremOfCubeOfAdditionFormulas
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic
import Definitions.hex_a1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameter
import Definitions.hex_af.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColA
import Definitions.hex_5f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MvPowerSeriesThreeEqZeroOfSubstLinesStatement
import Definitions.hex_47.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusStickelbergerDeterminantDefectOnLineStatement
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusStickelbergerSigmaStarDetComplexStatement
import Definitions.hex_1a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusStickelbergerTaylorDefectEqZeroStatement
import Definitions.hex_32.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModelParameterSeriesDerivTransportStatement
import Definitions.hex_20.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarCubeColumnsModelParameterSeriesStatement
import Definitions.hex_43.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarCubeWpDerivModelParameterSeriesStatement
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusStickelbergerDefectPadicOfComplexStatement
import Definitions.hex_30.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusStickelbergerDefectSubstFormalGroupLogStatement
import Definitions.hex_72.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetColumnOperationsModelParameterStatement
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusOneDatumModelLatticeAlgebraicDataStatement
import Definitions.hex_f0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusStickelbergerPadicDeterminantFormula
import Theorems.hex_9c.hex_f9.Thm_GlobalTheory_SerTransport_atU_eq
import Theorems.hex_7e.hex_78.Thm_GlobalTheory_T_det_column_operations_model_parameter
import Theorems.hex_91.hex_a5.Thm_GlobalTheory_T_frobeniusStickelbergerDeterminantDefect_on_line
import Theorems.hex_35.hex_d3.Thm_GlobalTheory_T_frobeniusStickelberger_defect_padic_of_complex
import Theorems.hex_31.hex_f3.Thm_GlobalTheory_T_frobeniusStickelberger_defect_subst_formal_group_log
import Theorems.hex_5b.hex_4a.Thm_GlobalTheory_T_frobeniusStickelberger_taylor_defect_eq_zero
import Theorems.hex_66.hex_39.Thm_GlobalTheory_T_frobenius_stickelberger_sigmaStar_det_complex
import Theorems.hex_59.hex_c4.Thm_GlobalTheory_T_genus_one_datum_model_lattice_algebraic_data
import Theorems.hex_6a.hex_a9.Thm_GlobalTheory_T_model_parameter_series_deriv_transport
import Theorems.hex_cd.hex_d1.Thm_GlobalTheory_T_mvPowerSeries_fin_three_eq_zero_of_subst_lines
import Theorems.hex_f9.hex_42.Thm_GlobalTheory_T_sigmaStarCube_wpDeriv_model_parameter_series
import Theorems.hex_8c.hex_6d.Thm_GlobalTheory_T_sigmaStar_cube_columns_model_parameter_series
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.FrobStick
open PowerSeries
theorem solution : ∀ D : D7, Formalism.MainNotions.Ext.CutA.PAdicFrobeniusStickelberger D := by
  intro D p _ cc δ g hA
  obtain ⟨hq, hL, h2, h3, hσ, v, hv, hw⟩ := GlobalTheory.T.genus_one_datum_model_lattice_algebraic_data D p cc δ g hA
  have ok : g.Ok := hA.2.2.2.2
  obtain ⟨hAa, hBa, hS, hAv, hBv⟩ := GlobalTheory.T.sigmaStar_cube_columns_model_parameter_series p g hq hL h2 h3 hσ v hv hw
  obtain ⟨hCa, hCv⟩ := GlobalTheory.T.sigmaStarCube_wpDeriv_model_parameter_series GlobalTheory.T.model_parameter_series_deriv_transport p g hq hL h2 h3 hσ v hv hw
  have hF : ∀ j, AlgEnt (![colA g.abelian₂, colB g.abelian₂ v, colC g.abelian₂ v] j) := by
    intro j; fin_cases j
    exacts [hAa, hBa, hCa]
  have h6 := GlobalTheory.T.frobeniusStickelberger_defect_padic_of_complex p g.lam _ (sgStar g.abelian₂) hF hσ (GlobalTheory.T.frobeniusStickelberger_taylor_defect_eq_zero GlobalTheory.T.mvPowerSeries_fin_three_eq_zero_of_subst_lines GlobalTheory.T.frobeniusStickelbergerDeterminantDefect_on_line GlobalTheory.T.frobenius_stickelberger_sigmaStar_det_complex g.abelian₂ hL v hv)
  obtain ⟨c0, c1, c2, c3, h7⟩ := GlobalTheory.T.frobeniusStickelberger_defect_subst_formal_group_log p g ok
  have h8 := h7 ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) _ _ h6
  have e : ∀ F : ℂ → ℂ, (PowerSeries.subst (C ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * g.l) (GL3Theta.ser1 g.lam F) : PowerSeries ℂ_[p]) = g.atU F :=
    fun F => (GlobalTheory.SerTransport.atU_eq g F).symm
  simp only [e, hS] at h8
  have hw0 : PowerSeries.constantCoeff g.wq = 1 := by
    have h := congrArg PowerSeries.constantCoeff hq
    simpa using h
  refine GlobalTheory.T.det_column_operations_model_parameter p (ePhi1 g.lam g.abelian₂ g.C g.wq) g.wq ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) g.C.r g.W.a₁ g.W.a₃ _ _ _ _ (Units.ne_zero _) hw0 c0 c1 c2 c3 ?_
  rw [← h8]
  congr 1
  ext i j
  fin_cases j <;> simp [hAv, hBv, hCv]
