-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBB.admissible_word_mem_bounded_letter_lists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:05:49.67003+00:00
-- url     : https://prove2.me/submissions/eb230f2d-39a1-4569-a4d6-e054fb70ebb0

import Definitions.hex_c5.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBStmt
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_08.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JointInstanceTheoremA
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Theorems.hex_38.hex_42.Thm_Formalism_FourierDecayAlt_P_PBB_len_le_cnt
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBB
open Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.PBB
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (v : Fin S.f) (a : List C.Letter) (ha : D.AdmAt S v a) :
    a ∈ C.listsUpTo (S.pts v) S.Ntop := by
  obtain ⟨w, rfl⟩ := ha
  have hlen : (w.1 v).length ≤ S.Ntop := le_trans (len_le_cnt S w v) w.2.2
  simp only [C.listsUpTo, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Fintype.mem_piFinset]
  refine ⟨(w.1 v).length, by omega, (w.1 v).get, fun j => ?_, List.ofFn_get _⟩
  simp only [Finset.mem_product, Finset.mem_univ, true_and, List.get_eq_getElem]
  have h1 := w.2.1.1 v j j.2
  have hnode : (if ((w.1 v)[j.1]).1 then ((w.1 v)[j.1]).2 else ((w.1 v)[j.1]).2 - 1) ∈ S.nodes v := by
    simp only [C.HidaSetting.nodes, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at h1 ⊢
    rcases h1 with h | h
    · exact Or.inl ⟨_, by omega, h⟩
    · exact Or.inr h
  simp only [C.HidaSetting.pts, Finset.mem_union, Finset.mem_image]
  split_ifs at hnode with hb
  · exact Or.inl hnode
  · exact Or.inr ⟨_, hnode, by ring⟩
end Formalism.FourierDecayAlt.P.PBB
