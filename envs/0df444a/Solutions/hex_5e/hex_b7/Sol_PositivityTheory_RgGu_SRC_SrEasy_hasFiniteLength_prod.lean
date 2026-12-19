-- Prove2me | solution 1 for PositivityTheory.RgGu.SRC.SrEasy.hasFiniteLength_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:31:04.101682+00:00
-- url     : https://prove2.me/submissions/3a73f3c2-5ec5-4275-a991-65135bb4ec43

import Mathlib
import Definitions.hex_59.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegTwo
import Definitions.hex_6b.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_HasFiniteLengthJacSub
import Definitions.hex_53.hex_5d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SegmentRepresentations_IsIrreduciblePiTensorSegTerm
import Definitions.hex_43.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SocleOfMultiplicityOne
import Definitions.hex_e0.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIrrRepInjectiveStatement
import Definitions.hex_68.hex_a8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_CuspStdSubGeneric
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_59.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobeniusReciprocityNonzero
import Definitions.hex_30.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcatApplyEquiv
import Definitions.hex_2d.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentJacquetTwoFactorSplit
import Definitions.hex_a4.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcatenatedJacquetMultiplicityFactorization
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_88.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SrEasy
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_d7.hex_b4.Thm_GlobalTheory_CompanionTheory_Published_bernsteinZelevinskyFiniteness
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_44.hex_78.Thm_GlobalTheory_LeviFactor_FinFixed_comp
import Theorems.hex_01.hex_10.Thm_GlobalTheory_ProdFiniteLength_multiProd_hasFiniteLength
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_64.hex_05.Thm_GlobalTheory_SmGL_isSmooth_twist
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.SegmentRepModel
namespace PositivityTheory.RgGu.SRC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace SrEasy
private theorem isSmooth_segTerm_segment_jacquet_subquotients {d l : ℕ} (σ : IrrRep (GL (Fin d) k)) (a : Fin l) :
    IsSmooth (segTerm σ.ρ l a) :=
  isSmooth_twist σ.smooth ((isSmoothChar_absPow _).comp _ continuous_glDet)
end SrEasy
open SrEasy
end PositivityTheory.RgGu.SRC
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.SegmentRepModel
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.SRC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open PositivityTheory.RgGu.SRC.SrEasy
namespace PositivityTheory.RgGu.SRC.SrEasy
theorem _root_.solution {d l : ℕ} (σ : IrrRep (GL (Fin d) k)) :
    HasFiniteLength (multiProd (consecBlocks l d) (segTerm σ.ρ l)) := by
  have h := GlobalTheory.ProdFiniteLength.multiProd_hasFiniteLength GlobalTheory.CompanionTheory.Published.bernsteinZelevinskyFiniteness k l (l * d)
    (fun _ => d)
    (fun a => ⟨σ.V, segTerm σ.ρ l a, isSmooth_segTerm_segment_jacquet_subquotients σ a, isIrreducible_twist σ.irr _⟩)
    (consecBlocks l d)
  exact h
end PositivityTheory.RgGu.SRC.SrEasy
