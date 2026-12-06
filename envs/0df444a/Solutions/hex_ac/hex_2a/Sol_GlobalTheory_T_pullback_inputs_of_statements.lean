-- Prove2me | solution 1 for GlobalTheory.T.pullback_inputs_of_statements
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:39:59.917485+00:00
-- url     : https://prove2.me/submissions/0d563a83-e994-4170-827b-c8db0a9dccf7

import Mathlib
import Definitions.hex_6a.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackInputsOfStatements
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_49.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackInputsOfStatementsStatement
import Theorems.hex_8c.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Giv_degree_of_system
import Theorems.hex_0a.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Giv_fibreDim
import Theorems.hex_5c.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_hsLinks_of_moriwaki
import Theorems.hex_5f.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Giv_lineFibre_holds
import Theorems.hex_98.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_Giv_metricLocal
import Theorems.hex_fb.hex_b8.Thm_GlobalTheory_CompanionTheory_Relay_kleiman_input_nef_ample_section_count
import Theorems.hex_48.hex_a7.Thm_GlobalTheory_T_convergence_rate_statement_holds
import Theorems.hex_95.hex_6d.Thm_GlobalTheory_T_convergence_statement_holds
import Theorems.hex_cd.hex_41.Thm_GlobalTheory_T_global_regularization_statement_holds
import Theorems.hex_8c.hex_d0.Thm_GlobalTheory_T_kleiman_genericPointSectionInput
import Theorems.hex_eb.hex_d2.Thm_GlobalTheory_T_projection_formula_of_arith_system
import Theorems.hex_4c.hex_09.Thm_GlobalTheory_T_pullback_statement_holds
import Theorems.hex_22.hex_99.Thm_GlobalTheory_T_rationality_of_resolution_statement
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_T_resolution_exists_of_resolution_statement
import Theorems.hex_cf.hex_af.Thm_GlobalTheory_T_signed_convergence_statement_holds
import Theorems.hex_41.hex_17.Thm_GlobalTheory_T_siu_inequality_integral_holds
import Theorems.hex_4f.hex_d9.Thm_GlobalTheory_T_uniform_integrability_statement_holds
import Theorems.hex_8b.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_KleimanNefF_kleimanNef_field_of_alt_1efe99403152
import Theorems.hex_ea.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_KleimanNef_proof_2967ca45910c
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.kleiman_input_nef_ample_section_count : GroundTheory.Heights₂.Heights.Kleiman.GenericPointSectionInput.Statement.{0, 0} → NefProductNonneg.Statement ∧ VeryAmpleNefPlusAmple.Statement ∧ SectionCount.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Relay.kleiman_input_nef_ample_section_count | exact GlobalTheory.CompanionTheory.Relay.kleiman_input_nef_ample_section_count | (intros; apply GlobalTheory.CompanionTheory.Relay.kleiman_input_nef_ample_section_count <;> assumption)
end
section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem kleimanNef_field_and_fibre : KleimanNefIntersectionNonneg ∧ KleimanNefFStatement := by
  have hF : KleimanNefFStatement :=
    GroundTheory.Heights₂.Heights.ForSecondHalf.KleimanNefF.kleimanNef_field_of_alt (GlobalTheory.T.kleiman_input_nef_ample_section_count GlobalTheory.T.kleiman_genericPointSectionInput).1
  exact ⟨GroundTheory.Heights₂.Heights.ForSecondHalf.KleimanNef.proof hF, hF⟩
end GlobalTheory.CompanionTheory.Ar.Giv
end
section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.kleiman_nef_criteria_hold : KleimanNefIntersectionNonneg ∧ KleimanNefFStatement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Giv.kleimanNef_field_and_fibre | exact GlobalTheory.CompanionTheory.Ar.Giv.kleimanNef_field_and_fibre | (intros; apply GlobalTheory.CompanionTheory.Ar.Giv.kleimanNef_field_and_fibre <;> assumption)
end
section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem pullbackInputs_of_hypotheses :
    ArithIntersectionSystemStatement → ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiHSStatement →
      ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiBigStatement → ResK.ResKStatement → GlobalTheory.CompanionTheory.Ar.PB.Inputs := by
  intro hII hHS hBig hRes
  exact ⟨⟨GlobalTheory.T.convergence_statement_holds, GlobalTheory.T.signed_convergence_statement_holds, GlobalTheory.T.convergence_rate_statement_holds, GlobalTheory.T.uniform_integrability_statement_holds, GlobalTheory.T.pullback_statement_holds, GlobalTheory.T.global_regularization_statement_holds⟩,
    ⟨GlobalTheory.T.resolution_exists_of_resolution_statement hRes, degree_of_system hII, (hsLinks_of_moriwaki hHS hBig).1⟩,
    ⟨GlobalTheory.T.rationality_of_resolution_statement hRes, metricLocal⟩,
    ⟨GlobalTheory.T.projection_formula_of_arith_system hII, lineFibre_holds, fibreDim⟩,
    ⟨GlobalTheory.T.kleiman_nef_criteria_hold.1, GlobalTheory.T.kleiman_nef_criteria_hold.2, GlobalTheory.T.siu_inequality_integral_holds⟩⟩
end GlobalTheory.CompanionTheory.Ar.Giv
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
set_option maxHeartbeats 1000000
theorem solution : ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement → ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiHSStatement → ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiBigStatement → ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → GlobalTheory.CompanionTheory.Ar.PB.Inputs := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Giv.pullbackInputs_of_hypotheses | exact GlobalTheory.CompanionTheory.Ar.Giv.pullbackInputs_of_hypotheses | (intros; apply GlobalTheory.CompanionTheory.Ar.Giv.pullbackInputs_of_hypotheses <;> assumption)
