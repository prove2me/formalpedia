-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KillU.exists_iw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:43:28.595266+00:00
-- url     : https://prove2.me/submissions/3243cbe6-ed01-4c3c-8b4b-0abfc6da841d

import Mathlib
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_90.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_CommonEigenvectors_KillPoly
import Definitions.hex_cf.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_DiagonalInfinityValues_InfGLValDiag
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_da.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_CasimirOnParabolicInduction
import Definitions.hex_97.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieOneLMemZalg
import Definitions.hex_e1.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStableBdSub
import Definitions.hex_93.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductSubsetSumVanishesStatement
import Definitions.hex_1c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorSumAnnihilatorStatement
import Definitions.hex_7d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperatorsStatement
import Definitions.hex_c5.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivAtTorusTranslateStatement
import Definitions.hex_6a.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentialPolynomialSolutionSpaceStatement
import Definitions.hex_be.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRecurrencePolynomialStatement
import Definitions.hex_18.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusElementLeviEmbeddingStatement
import Definitions.hex_70.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsExponentPolynomialDiscrete
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c5.hex_4c.Thm_GlobalTheory_CompanionTheory_CTFin_CapFactor_exists_unip_of_mem
import Theorems.hex_da.hex_fd.Thm_GlobalTheory_CompanionTheory_CTFin_CapFactor_lev_eq_leviEmb
import Theorems.hex_a1.hex_ab.Thm_GlobalTheory_CompanionTheory_CTFin_CapFactor_two_sum
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_16.hex_a2.Thm_GlobalTheory_IsoTorus_exists_iwasawa
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_13.hex_eb.Thm_GlobalTheory_SmGL_UnitInd_exists_iwasawa
import Theorems.hex_e1.hex_06.Thm_GlobalTheory_SpehInfChar_exists_iwasawa
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_a5.hex_10.Thm_PositivityTheory_Rg_Rs_PInfInd2A_levPair_eta
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KillU
open GlobalTheory.CompanionTheory.CTFin PositivityTheory.Affgl GlobalTheory.PRep GlobalTheory.CuspRep.LocEx PositivityTheory.Rg.Rs.JFinTr
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CompanionTheory.KillU
theorem _root_.solution (r s : ℕ) (x : GA E (r + s)) : ∃ (v : BlockIx (r + s) r → Ad E) (p : GA E r × GA E s)
    (k : Kinf E (r + s)) (g : GL (Fin (r + s)) (Af E)),
    x = unip v * lev (Ad E) r s p * (infGL E (r + s) (Unitary.toUnits k) * finGL E (r + s) g) := by
  have h : ∑ i, (![r, s] : Fin 2 → ℕ) i = r + s := CapFactor.two_sum _
  obtain ⟨v, hv, m, k, g, rfl⟩ := GlobalTheory.SpehInfChar.exists_iwasawa E (![r, s]) h x
  obtain ⟨xv, rfl⟩ := CapFactor.exists_unip_of_mem ![r, s] h hv
  refine ⟨xv, (m 0, m 1), k, g, ?_⟩
  have e := CapFactor.lev_eq_leviEmb (![r, s]) h (m 0, m 1)
  rw [PositivityTheory.Rg.Rs.PInfInd2A.levPair_eta] at e
  exact congrArg (fun z : GA E (r + s) => (show GA E (r + s) from unip xv) * z *
    (infGL E (r + s) (Unitary.toUnits k) * finGL E (r + s) g)) e.symm
end GlobalTheory.CompanionTheory.KillU
