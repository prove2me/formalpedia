-- Prove2me | solution 2 for CompanionTheory.RgGu.SRC.exists_perm_of_isSubquotient_jac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:24:21.951971+00:00
-- url     : https://prove2.me/submissions/a59aa724-63aa-4f04-a58f-f5c9f5048c1d

import Mathlib
import Definitions.hex_c8.hex_af.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_ExistsPermOfIsSubquotientJac
import Definitions.hex_e4.hex_fb.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_IsSubquotientJacMultiProdOfSub
import Definitions.hex_a1.hex_23.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_HasFiniteLengthJacSub
import Definitions.hex_58.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeometricLemmaCellOneBlockSwapEquiv
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_2f.hex_44.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SrPerm
import Theorems.hex_e9.hex_e1.Thm_CompanionTheory_RgGu_SRC_SrPerm_exists_perm_of_cell
import Theorems.hex_63.hex_3b.Thm_CompanionTheory_Pf1_SegRepC_MultOne_hasFiniteLength_segTerm
import Theorems.hex_41.hex_53.Thm_CompanionTheory_Pf1_SegRepC_MultOne_isSmooth_segTerm
import Theorems.hex_44.hex_3c.Thm_CompanionTheory_Pf1_SegRepC_Perm_entries_zero_or_d
import Theorems.hex_20.hex_52.Thm_CompanionTheory_Pf1_SegRepC_Perm_exists_perm_of_cell
import Theorems.hex_bb.hex_ff.Thm_GlobalTheory_SmGL_exists_cell_of_isSubquotient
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
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.SegmentRepModel
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.SRC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option synthInstance.maxHeartbeats 400000
namespace CompanionTheory.RgGu.SRC
theorem _root_.solution (hG : GeometricLemma) {d l : ℕ} (hd : 0 < d) (hl : 0 < l)
    (σ : IrrRep (GL (Fin d) k)) (hσ : IsCuspidal σ.ρ)
    {X : Type} [AddCommGroup X] [Module ℂ X] (π : Representation ℂ (Levi k fun _ : Fin l => Fin d) X)
    (hπ : π.IsIrreducible)
    (h : IsSubquotient π (jac (consecBlocks l d) (multiProd (consecBlocks l d) (segTerm σ.ρ l)))) :
    ∃ w : Equiv.Perm (Fin l), Nonempty (π.Equiv (piTensor fun a => segTerm σ.ρ l (w a))) := by
  obtain ⟨b, f, g, s, hs, hπs⟩ := exists_cell_of_isSubquotient (hG k).1 (hG k).2
    (consecBlocks l d) (consecBlocks l d) (CompanionTheory.Pf1.SegRepC.MultOne.isSmooth_segTerm σ)
    (CompanionTheory.Pf1.SegRepC.MultOne.hasFiniteLength_segTerm σ) hπ h
  exact SrPerm.exists_perm_of_cell hd σ b (CompanionTheory.Pf1.SegRepC.Perm.entries_zero_or_d hd σ hσ b f s hs) f g s hs
    π hπ hπs
end CompanionTheory.RgGu.SRC
