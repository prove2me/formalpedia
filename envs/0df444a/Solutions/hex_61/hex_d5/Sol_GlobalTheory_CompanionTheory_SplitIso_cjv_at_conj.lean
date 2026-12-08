-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitIso.cjv_at_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:02:43.182416+00:00
-- url     : https://prove2.me/submissions/cf6c11ed-0673-4724-a419-fd87678b16b3

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
import Definitions.hex_3e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteConjugacyExists
import Definitions.hex_87.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictionVanishing
import Definitions.hex_ce.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_G8FiniteAuxiliaryStatement
import Definitions.hex_b3.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComparisonInert
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_53.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairLocalAuxiliaryStatement
import Theorems.hex_f8.hex_7f.Thm_GlobalTheory_CompanionTheory_SplitIso_exists_projv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_00.hex_df.Thm_Formalism_UG_Final_SplitIso
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts
import Theorems.hex_7f.hex_d6.Thm_GlobalTheory_CompanionTheory_EulerV_cjv_spec
import Theorems.hex_19.hex_81.Thm_GlobalTheory_CompanionTheory_RegroupFin_cjv_spec
import Theorems.hex_ce.hex_44.Thm_GlobalTheory_CuspRep_pLoc_conjFin
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin GlobalTheory.CompanionTheory.LocalHypotheses
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitIso
open GlobalTheory.SplitPts GlobalTheory.CompanionTheory.CjEx GlobalTheory.CompanionTheory.EulerV
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {v : PlF E}
namespace GlobalTheory.CompanionTheory.SplitIso
theorem _root_.solution (hC : CjEx) {w : Above v} (hs : IsSplitAt w.1) (x : Av v) :
    cjv v x (conjAbove w) = psiA w (x w) := by
  obtain ⟨X, rfl⟩ := exists_projv hs x
  rw [← GlobalTheory.CompanionTheory.RegroupFin.cjv_spec hC v X]
  exact (pLoc_conjFin (conjE E) X (conjSrc (conjE E) w.1)).trans (conjLoc_pLoc w.1 X)
end GlobalTheory.CompanionTheory.SplitIso
