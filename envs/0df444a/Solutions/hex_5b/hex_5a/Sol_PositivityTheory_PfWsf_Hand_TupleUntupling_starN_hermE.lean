-- Prove2me | solution 1 for PositivityTheory.PfWsf.Hand.TupleUntupling.starN_hermE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:58:44.548569+00:00
-- url     : https://prove2.me/submissions/7ccbd921-f9da-42f6-9f21-66b8cfce4dde

import Mathlib
import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
import Definitions.hex_db.hex_85.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_WeilSiegelFormula_WeilSiegelSchwartz_HermitianIntegrability_UntupTupOf
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_6b.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralContinuousStatement
import Definitions.hex_69.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralLocallySummableBoundStatement
import Definitions.hex_c2.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoissonSummationHermitianLatticeStatement
import Definitions.hex_d4.hex_cf.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_WeilSiegelFormula_WeilSiegelSchwartz_HermitianIntegrability_ExistsIntegralEqMul
import Theorems.hex_0a.hex_8f.Thm_PositivityTheory_PfWsf_Hand_TupleUntupling_exists_integral_eq_mul
import Theorems.hex_15.hex_34.Thm_PositivityTheory_PfWsf_Hand_TupleUntupling_gramR_untup
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_77.hex_2f.Thm_Formalism_IndefR_Eqv_ae_facts
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_CovolumeOneSelfDual_unfold
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_Eis_Conv_Bdd_comp
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_db.hex_f0.Thm_GlobalTheory_TowerRestrict_lattice_Mx
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_46.hex_84.Thm_PositivityTheory_PfWsf_Hand_TupleUntupling_tupOf_untup
import Theorems.hex_f8.hex_23.Thm_PositivityTheory_PfWsf_Hand_TupleUntupling_untup_tupOf
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open PositivityTheory PositivityTheory.PfWsf PositivityTheory.PfWsf.Hand PositivityTheory.PfWsf.Hand.TupleUntupling
variable {D : D7}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
namespace PositivityTheory.PfWsf.Hand.TupleUntupling
theorem _root_.solution (V : HSp D) {r : ℕ} (ψ : AddChar (AF D.host.F) ℂ) (μ : Measure (Mx D V.rank r))
    (hμ : μ.IsAddHaarMeasure) (dx : Measure (Fin r → Fin V.rank → AE D)) (hdx : dx.IsAddHaarMeasure) :
    ∃ c : ℂ, ∀ (Φ : (Fin r → Fin V.rank → AE D) → ℂ) (b : hermA D r),
      starN D.sp.cm.sig V.gram ψ dx Φ (hermE D r b) = c * Jt ψ V μ (fun y => Φ (untup y)) b := by
  obtain ⟨k1, k2, k3, -, -, -⟩ := lattice_Mx D V.rank r
  haveI : IsTopologicalAddGroup (Mx D V.rank r) := k1
  haveI : LocallyCompactSpace (Mx D V.rank r) := k2
  haveI : SecondCountableTopology (Mx D V.rank r) := k3
  haveI : BorelSpace (Mx D V.rank r) := ⟨rfl⟩
  obtain ⟨j1, -, -, i4, i5⟩ := Formalism.IndefR.Eqv.ae_facts D
  haveI : BorelSpace (Fin V.rank → AE D) := Pi.borelSpace
  haveI : BorelSpace (Fin r → Fin V.rank → AE D) := Pi.borelSpace
  obtain ⟨c, hc⟩ := exists_integral_eq_mul (tupOf (D := D) (m := V.rank) (r := r)) untup untup_tupOf tupOf_untup
    (fun _ _ => rfl) (continuous_matrix fun i a => (continuous_apply i).comp (continuous_apply a))
    (continuous_pi fun a => continuous_pi fun i => continuous_id.matrix_elem i a) dx hdx μ hμ
  refine ⟨c, fun Φ b => ?_⟩
  unfold starN Jt
  rw [← hc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  have hg := gramR_untup V (tupOf X)
  change Φ X * ψ (_ * Algebra.trace _ _
    (Matrix.trace (b.1 * gramR (AF D.host.F) D.sp.cm.sig V.gram (untup (tupOf X))))) = _
  rw [hg]
  rfl
end PositivityTheory.PfWsf.Hand.TupleUntupling
