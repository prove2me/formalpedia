-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ColumnSplitting.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:19:00.924644+00:00
-- url     : https://prove2.me/submissions/528066d9-87db-4c1a-bea5-081bdfbf3c1f

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_56.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteOnCompactsOrbitMeasureStatement
import Definitions.hex_65.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitMeasureConcentratedOnQuadricStatement
import Definitions.hex_ce.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitMeasureTranslationInvariantStatement
import Definitions.hex_04.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitMeasureGLRightScalingStatement
import Definitions.hex_cc.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LawOfOrbitMeasureStatement
import Definitions.hex_c0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitMeasureUnitaryGroupInvariantStatement
import Definitions.hex_31.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitMeasureIntegralPointsNonzeroStatement
import Definitions.hex_02.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainPropertyStatement
import Definitions.hex_8e.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitFinitenessOfLatticeBoundStatement
import Definitions.hex_d9.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramFrameIdentitiesStatement
import Definitions.hex_eb.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbscissaConvergenceIdentityStatement
import Definitions.hex_1f.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JoinedProjectionFormulaStatement
import Definitions.hex_66.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JoinedBlockFormulaStatement
import Definitions.hex_1d.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtensionByZeroOrbitFormulaStatement
import Definitions.hex_6e.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentShiftInvarianceStatement
import Definitions.hex_25.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedSectionLocalIntegrabilityStatement
import Definitions.hex_c4.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedIntegralsFourFactorsStatement
import Definitions.hex_0c.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableThetaKernelProductStatement
import Definitions.hex_2b.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableThetaKernelFibersStatement
import Definitions.hex_12.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOrbitalIntegralUnipotentStatement
import Definitions.hex_8c.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetNeZeroOfGramNondegenerateStatement
import Definitions.hex_02.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsLast
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d0.hex_f9.Thm_GlobalTheory_T_abscissa_convergence_identity
import Theorems.hex_d2.hex_01.Thm_GlobalTheory_T_continuous_orbital_integral_unipotent
import Theorems.hex_d6.hex_f1.Thm_GlobalTheory_T_det_ne_zero_of_gram_nondegenerate
import Theorems.hex_6f.hex_9f.Thm_GlobalTheory_T_extension_by_zero_orbit_formula
import Theorems.hex_b6.hex_43.Thm_GlobalTheory_T_finite_on_compacts_orbit_measure
import Theorems.hex_d1.hex_ac.Thm_GlobalTheory_T_fundamental_domain_property
import Theorems.hex_1d.hex_61.Thm_GlobalTheory_T_induced_section_local_integrability
import Theorems.hex_61.hex_9d.Thm_GlobalTheory_T_integrable_theta_kernel_fibers
import Theorems.hex_7e.hex_29.Thm_GlobalTheory_T_integrable_theta_kernel_product
import Theorems.hex_dc.hex_17.Thm_GlobalTheory_T_iterated_integrals_four_factors
import Theorems.hex_92.hex_e9.Thm_GlobalTheory_T_joined_block_formula
import Theorems.hex_60.hex_34.Thm_GlobalTheory_T_joined_projection_formula
import Theorems.hex_3f.hex_91.Thm_GlobalTheory_T_law_of_orbit_measure
import Theorems.hex_94.hex_df.Thm_GlobalTheory_T_orbit_finiteness_of_lattice_bound
import Theorems.hex_20.hex_43.Thm_GlobalTheory_T_orbit_measure_GL_right_scaling
import Theorems.hex_30.hex_e4.Thm_GlobalTheory_T_orbit_measure_concentrated_on_quadric
import Theorems.hex_7c.hex_60.Thm_GlobalTheory_T_orbit_measure_integral_points_nonzero
import Theorems.hex_a4.hex_7e.Thm_GlobalTheory_T_orbit_measure_translation_invariant
import Theorems.hex_f0.hex_b3.Thm_GlobalTheory_T_orbit_measure_unitary_group_invariant
import Theorems.hex_fb.hex_7d.Thm_GlobalTheory_T_unipotent_shift_invariance
import Theorems.hex_5c.hex_11.Thm_GlobalTheory_T_zeta_polynomial_identity
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CompanionTheory.ColumnSplitting
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColumnSplitting
namespace GlobalTheory.CompanionTheory.ColumnSplitting
theorem _root_.solution : IdemEx → LatBound → QK → IkSch → ThetaSideMeasure := by
  intro _ hLat hQK hIk D n t B W d hn I θ hθ μ hμ b₀ hb x₀ hx
  have hdx := GlobalTheory.T.det_ne_zero_of_gram_nondegenerate D W b₀ hb x₀ hx
  have hDom := GlobalTheory.T.fundamental_domain_property
  have hOF := GlobalTheory.T.orbit_finiteness_of_lattice_bound hLat
  have hZ := GlobalTheory.T.zeta_polynomial_identity
  have hA := GlobalTheory.T.abscissa_convergence_identity
  have hJ := GlobalTheory.T.joined_projection_formula
  have hB := GlobalTheory.T.joined_block_formula
  have hE := GlobalTheory.T.extension_by_zero_orbit_formula
  have hS := GlobalTheory.T.unipotent_shift_invariance
  have hL := GlobalTheory.T.induced_section_local_integrability
  have hF := GlobalTheory.T.iterated_integrals_four_factors
  refine ⟨nuT hn I μ x₀, ⟨GlobalTheory.T.finite_on_compacts_orbit_measure D n t B W d hn I μ hμ b₀ hb x₀ hx, GlobalTheory.T.orbit_measure_concentrated_on_quadric hZ hA D n t B W d hn I μ hμ b₀ hb x₀ hx,
    fun h _ => GlobalTheory.T.orbit_measure_unitary_group_invariant hQK GlobalTheory.T.law_of_orbit_measure D n t B W d hn I μ hμ x₀ h,
    fun y _ => GlobalTheory.T.orbit_measure_translation_invariant D n t B W d hn I μ hμ x₀ y,
    fun g _ => GlobalTheory.T.orbit_measure_GL_right_scaling D n t B W d hn I μ hμ x₀ g⟩,
    GlobalTheory.T.orbit_measure_integral_points_nonzero D n t B W d hn I μ hμ x₀, fun Φ hΦ η hη => ?_⟩
  have hc := GlobalTheory.T.integrable_theta_kernel_product hIk hDom hOF hS hL hF hB D n t B W d hn I θ hθ μ hμ x₀ hdx Φ hΦ η hη
  obtain ⟨h1, h2⟩ := GlobalTheory.T.integrable_theta_kernel_fibers hZ hA hJ hE hF D n t B W d hn I θ hθ μ hμ b₀ hb x₀ hx Φ hΦ η hη hc
  exact ⟨h1, GlobalTheory.T.continuous_orbital_integral_unipotent hIk hDom hOF hS hB hE D n t B W d hn I θ hθ x₀ hdx Φ hΦ, h2⟩
end GlobalTheory.CompanionTheory.ColumnSplitting
