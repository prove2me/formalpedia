-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBB.prod_sum_words
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:42:24.34214+00:00
-- url     : https://prove2.me/submissions/0da9f19d-0955-423e-9d92-01d8df0dae44

import Definitions.hex_c5.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBStmt
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_08.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JointInstanceTheoremA
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Theorems.hex_74.hex_0a.Thm_Formalism_FourierDecayAlt_P_PBB_admissible_length_of_places
import Theorems.hex_bd.hex_2d.Thm_Formalism_FourierDecayAlt_P_PBB_mem_Wb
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
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (n : ℕ) (hn : n ≤ S.Ntop)
    (U : Fin S.f → Finset (List C.Letter)) (θ : Fin S.f → List C.Letter → ℝ)
    (hU : ∀ v, KB.LocProb S v n (U v) (θ v)) (G : Fin S.f → List C.Letter → ℂ) :
    ∑ w' ∈ S.base.Wb n, ((∏ v, θ v (w'.1 v) : ℝ) : ℂ) * ∏ v, G v (w'.1 v) =
      ∏ v, ∑ a ∈ U v, (θ v a : ℂ) * G v a := by
  rw [Finset.prod_univ_sum]
  have hsub : Fintype.piFinset U ⊆ (S.base.Wb n).map (Function.Embedding.subtype _) := by
    intro p hp
    rw [Fintype.mem_piFinset] at hp
    have hadm : S.AdmN p :=
      admissible_length_of_places S p (fun v => ((hU v).2 _ (hp v)).1) n hn (fun v => ((hU v).2 _ (hp v)).2)
    refine Finset.mem_map.mpr ⟨⟨p, hadm⟩, mem_Wb S n ⟨p, hadm⟩ fun v => (hU v).2 _ (hp v), rfl⟩
  have hzero : ∀ p ∈ (S.base.Wb n).map (Function.Embedding.subtype _), p ∉ Fintype.piFinset U →
      ∏ v, (θ v (p v) : ℂ) * G v (p v) = 0 := by
    intro p _ hp
    rw [Fintype.mem_piFinset] at hp
    push Not at hp
    obtain ⟨v, hv⟩ := hp
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by rw [(hU v).1.2.1 _ hv]; simp)
  rw [Finset.sum_subset hsub hzero, Finset.sum_map]
  refine Finset.sum_congr rfl fun w' _ => ?_
  simp only [Function.Embedding.coe_subtype]
  push_cast
  rw [Finset.prod_mul_distrib]
end Formalism.FourierDecayAlt.P.PBB
