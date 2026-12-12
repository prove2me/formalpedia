-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CapCoeff.capR_mul_capS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:17:04.52698+00:00
-- url     : https://prove2.me/submissions/2e447668-06c5-419c-9412-8b3dfbe2f59b

import Mathlib
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_90.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_CommonEigenvectors_KillPoly
import Definitions.hex_cf.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_DiagonalInfinityValues_InfGLValDiag
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_da.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_CasimirOnParabolicInduction
import Definitions.hex_97.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieOneLMemZalg
import Definitions.hex_e1.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStableBdSub
import Definitions.hex_e4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliLeviFactorizationSum
import Definitions.hex_73.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftedCapelliDeterminantSubleadingCoeffTrace
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
import Theorems.hex_f8.hex_ce.Thm_GlobalTheory_CompanionTheory_CapCoeff_qdet_commute_of
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_CompanionTheory_CTFin_CapFactor_capR_commute_capS
import Theorems.hex_1e.hex_95.Thm_GlobalTheory_CuspRep_Eop_comm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ENNReal
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.Conc
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapCoeff
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CompanionTheory.CapCoeff
theorem _root_.solution (r s : ℕ) (τ τ' : E →+* ℂ) (u v : ℂ) :
    GlobalTheory.CompanionTheory.CTFin.capR r s τ u * GlobalTheory.CompanionTheory.CTFin.capS r s τ' v =
      GlobalTheory.CompanionTheory.CTFin.capS r s τ' v * GlobalTheory.CompanionTheory.CTFin.capR r s τ u := by
  by_cases h : τ = τ'
  · subst h
    exact (GlobalTheory.CompanionTheory.CTFin.CapFactor.capR_commute_capS r s τ u v).eq
  · unfold GlobalTheory.CompanionTheory.CTFin.capR GlobalTheory.CompanionTheory.CTFin.capS
    exact qdet_commute_of _ _ (fun i j k l => Eop_comm h _ _ _ _) _ _
end GlobalTheory.CompanionTheory.CapCoeff
