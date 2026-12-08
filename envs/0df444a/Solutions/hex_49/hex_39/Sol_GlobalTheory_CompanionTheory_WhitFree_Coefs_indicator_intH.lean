-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitFree.Coefs.indicator_intH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:25:07.749218+00:00
-- url     : https://prove2.me/submissions/8b65ad21-541d-4fae-afb4-5dbeda4583d9

import Mathlib
import Definitions.hex_f5.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramNear
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_95.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSiegelWeilUnramifiedMeasureStatement
import Definitions.hex_c2.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanSiegelWeilMeasureStatement
import Definitions.hex_c6.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductAlmostAllStandardStatement
import Definitions.hex_0d.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizableSiegelWeilFiniteSetStatement
import Definitions.hex_a6.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilConvergentRangeStatement
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_c7.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilProductOverPlacesStatement
import Definitions.hex_fd.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatIntegrableAnyHaarStatement
import Definitions.hex_c5.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianEulerProductStandardStatement
import Definitions.hex_0d.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FubiniFourierHermitianIntegralStatement
import Definitions.hex_59.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeGramIntegralAlmostAllStatement
import Definitions.hex_96.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_HermitianLatticeMemIffEntries
import Definitions.hex_6f.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_AdelicSiegelWeilCoefficientEq
import Theorems.hex_3f.hex_4e.Thm_GlobalTheory_CompanionTheory_WhitFree_Coefs_mem_intH_iff
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1e.hex_ab.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_TestN_mem_intH_iff
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.Coefs
namespace GlobalTheory.CompanionTheory.WhitFree.Coefs
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {d n : ℕ} (b : Module.Basis (Fin d) F E) (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) (B : HermR (AF F) σ n)
    (h3 : ∀ v, v ∉ S → ∀ Y : HermR (Fv F v) σ n, Y ∈ GlobalTheory.CompanionTheory.SiegelND.Coef.latH σ b v n ↔
      (fun a i => (Y : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) a i) ∈ (latV (M := n) (n := n) b v : Set (Fin n → Fin n → Fv F v ⊗[F] E))) :
    (intH σ b S).indicator (fun _ => (1 : ℂ)) B =
      (GlobalTheory.CompanionTheory.SiegelND.Coef.intH σ b n S).indicator (fun _ => (1 : ℂ)) (GlobalTheory.CompanionTheory.SiegelND.Coef.hermFin σ B) := by
  classical
  have hiff := mem_intH_iff b S B h3
  by_cases h : B ∈ intH σ b S
  · exact (Set.indicator_of_mem h (fun _ => (1 : ℂ))).trans (Set.indicator_of_mem (hiff.1 h) (fun _ => (1 : ℂ))).symm
  · exact (Set.indicator_of_notMem h (fun _ => (1 : ℂ))).trans (Set.indicator_of_notMem (fun h' => h (hiff.2 h')) (fun _ => (1 : ℂ))).symm
end GlobalTheory.CompanionTheory.WhitFree.Coefs
