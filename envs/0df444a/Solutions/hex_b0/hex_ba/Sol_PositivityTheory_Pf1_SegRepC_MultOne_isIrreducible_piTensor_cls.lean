-- Prove2me | solution 1 for PositivityTheory.Pf1.SegRepC.MultOne.isIrreducible_piTensor_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:46:49.086765+00:00
-- url     : https://prove2.me/submissions/9baacccd-65a6-4e03-bfb6-2da198215a3d

import Mathlib
import Definitions.hex_59.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegTwo
import Definitions.hex_90.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPosOfSocle
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_73.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_MultOne
import Theorems.hex_c3.hex_5a.Thm_GlobalTheory_CompanionTheory_SocleFrob_exists_eq_smul_id
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_11.hex_9c.Thm_GlobalTheory_ProdFiniteLength_piTensor_isIrreducible_of_schur
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.SegmentRepModel
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.SegRepC PositivityTheory.Pf1.SegRepC.MultOne
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Pf1.SegRepC.MultOne
theorem _root_.solution {ι : Type} [Finite ι] {n : ι → ℕ}
    (s : ∀ j, IrrCl (GL (Fin (n j)) k)) : (piTensor fun j => (s j).rep.ρ).IsIrreducible :=
  GlobalTheory.ProdFiniteLength.piTensor_isIrreducible_of_schur _ (fun j => (s j).rep.irr)
    fun j φ hφ => GlobalTheory.CompanionTheory.SocleFrob.exists_eq_smul_id _ (s j).rep.smooth (s j).rep.irr φ hφ
end PositivityTheory.Pf1.SegRepC.MultOne
