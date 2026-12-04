-- Prove2me | solution 1 for P2M_PositivityTheory_Pf1_SegRepC_PiLocalization__isSubquotient_jac_of_le_3235ebe0751e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:21:04.663154+00:00
-- url     : https://prove2.me/submissions/ecdde966-2c76-4bee-8499-fae2aa5c4031

import Mathlib
import Definitions.hex_59.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegTwo
import Definitions.hex_b2.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivOfMultiplicityOneUniqueFactor
import Definitions.hex_d4.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetQuotientEigenvector
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_53.hex_5d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SegmentRepresentations_IsIrreduciblePiTensorSegTerm
import Definitions.hex_43.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SocleOfMultiplicityOne
import Definitions.hex_a5.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_IsSubquotientJacOfLe
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_61.hex_06.Thm_GlobalTheory_CompanionTheory_JacExp_isSmooth_sub
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_64.hex_63.Thm_GlobalTheory_JacquetExact_isSubquotient_jac
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_1e.hex_20.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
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
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.SegmentRepModel
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.SegRepC PositivityTheory.Pf1.SegRepC.PiLocalization₂
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option synthInstance.maxHeartbeats 400000
namespace PositivityTheory.Pf1.SegRepC.PiLocalization₂
theorem _root_.solution {d l : ℕ} (σ : IrrRep (GL (Fin d) k))
    {S T : Subrepresentation (multiProd (consecBlocks l d) (segTerm σ.ρ l))} (hST : S.toSubmodule ≤ T.toSubmodule)
    {X : Type} [AddCommGroup X] [Module ℂ X] {π : Representation ℂ (Levi k fun _ : Fin l => Fin d) X}
    (h : IsSubquotient π (jac (consecBlocks l d) S.toRepresentation)) :
    IsSubquotient π (jac (consecBlocks l d) T.toRepresentation) :=
  h.trans (GlobalTheory.JacquetExact.isSubquotient_jac (d := fun _ => d) (consecBlocks l d)
    (GlobalTheory.CompanionTheory.JacExp.isSmooth_sub (isSmooth_parInd _ _) T)
    (IsSubquotient.of_injective ⟨Submodule.inclusion hST, fun _ => rfl⟩ (Submodule.inclusion_injective hST)))
end PositivityTheory.Pf1.SegRepC.PiLocalization₂
