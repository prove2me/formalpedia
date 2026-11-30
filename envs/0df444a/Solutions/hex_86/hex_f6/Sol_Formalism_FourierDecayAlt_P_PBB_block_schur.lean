-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBB.block_schur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:43:13.916128+00:00
-- url     : https://prove2.me/submissions/f445d2d0-7acb-4250-9015-909cee130746

import Definitions.hex_c5.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBStmt
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_08.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JointInstanceTheoremA
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Theorems.hex_be.hex_13.Thm_Formalism_FourierDecayAlt_P_B1_decay
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_bc.hex_ae.Thm_Formalism_FourierDecayAlt_P_Dx1_psd_pull
import Theorems.hex_97.hex_26.Thm_Formalism_FourierDecayAlt_P_JCx1_decay_psd_compress
import Theorems.hex_67.hex_9c.Thm_Formalism_FourierDecayAlt_P_JCx1_decay_psd_pull
import Theorems.hex_17.hex_ca.Thm_Formalism_FourierDecayAlt_P_JCx1_decay_psd_two_cs
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_df.hex_ad.Thm_Formalism_FourierDecayAlt_P_schur_product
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
namespace Formalism.FourierDecayAlt.P.PBB
theorem _root_.solution {X ι : Type} [Fintype ι] (Y : Finset X) (κ : X → X → ℂ) (hκ : TB.PSDOn Y κ)
    (a w b : ι → X → X → ℂ) (hB : ∀ v, KB.BlockPSD Y Y (a v) (w v) (b v)) :
    ‖∑ p ∈ Y, ∑ q ∈ Y, κ p q * ∏ v, w v p q‖ ≤
      ((∑ p ∈ Y, ∑ q ∈ Y, κ p q * ∏ v, a v p q).re + (∑ p ∈ Y, ∑ q ∈ Y, κ p q * ∏ v, b v p q).re) / 2 := by
  let el : X ⊕ X → X := Sum.elim id id
  have hK : TB.PSDOn (Y.disjSum Y) (fun x y => κ (el x) (el y)) :=
    Formalism.FourierDecayAlt.P.JCx1.decay.psd_pull Y κ hκ (Y.disjSum Y) el (by
      intro x hx
      rcases x with p | p
      · rw [Finset.inl_mem_disjSum] at hx; exact hx
      · rw [Finset.inr_mem_disjSum] at hx; exact hx)
  have hB2 : ∀ v, ∃ K : X ⊕ X → X ⊕ X → ℂ, TB.PSDOn (Y.disjSum Y) K ∧
      ∀ p q, K (.inl p) (.inl q) = a v p q ∧ K (.inl p) (.inr q) = w v p q ∧ K (.inr p) (.inr q) = b v p q :=
    fun v => ⟨_, hB v, fun p q => ⟨rfl, rfl, rfl⟩⟩
  choose K hKp hKv using hB2
  let M : Option ι → X ⊕ X → X ⊕ X → ℂ := fun o => match o with
    | none => fun x y => κ (el x) (el y)
    | some v => K v
  have hM : ∀ o, TB.PSDOn (Y.disjSum Y) (M o) := by
    intro o
    rcases o with _ | v
    · exact hK
    · exact hKp v
  have hP := Formalism.FourierDecayAlt.P.schur_product (X ⊕ X) (Option ι) (Y.disjSum Y) M hM
  have h2 := Formalism.FourierDecayAlt.P.JCx1.decay.psd_compress (Y.disjSum Y) (fun x y => ∏ o, M o x y) hP
    (fun _ : Fin 2 => Y) (fun j => if j = 0 then Sum.inl else Sum.inr) (by
      intro j h hh
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]; rw [Finset.inl_mem_disjSum]; exact hh
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]; rw [Finset.inr_mem_disjSum]; exact hh)
  obtain ⟨hcs, hA, hB'⟩ := Formalism.FourierDecayAlt.P.JCx1.decay.psd_two_cs _ h2
  simp only [Matrix.of_apply, Fintype.prod_option, Fin.isValue, one_ne_zero, ↓reduceIte, M, el, Sum.elim_inl,
    Sum.elim_inr, id, hKv] at hcs hA hB'
  set W := ∑ p ∈ Y, ∑ q ∈ Y, κ p q * ∏ v, w v p q
  set A := (∑ p ∈ Y, ∑ q ∈ Y, κ p q * ∏ v, a v p q).re
  set B := (∑ p ∈ Y, ∑ q ∈ Y, κ p q * ∏ v, b v p q).re
  have hW : ‖W‖ ^ 2 ≤ A * B := hcs
  have hA0 : 0 ≤ A := hA
  have hB0 : 0 ≤ B := hB'
  have hn := norm_nonneg W
  nlinarith [sq_nonneg (A - B), sq_nonneg (‖W‖ - (A + B) / 2)]
end Formalism.FourierDecayAlt.P.PBB
