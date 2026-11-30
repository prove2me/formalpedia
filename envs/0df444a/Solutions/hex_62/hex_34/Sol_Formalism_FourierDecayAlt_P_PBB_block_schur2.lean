-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBB.block_schur2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:00:22.680541+00:00
-- url     : https://prove2.me/submissions/ed36ad17-d87c-4685-97ac-1ccf9b82b099

import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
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
import Theorems.hex_97.hex_26.Thm_Formalism_FourierDecayAlt_P_JCx1_decay_psd_compress
import Theorems.hex_17.hex_ca.Thm_Formalism_FourierDecayAlt_P_JCx1_decay_psd_two_cs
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
theorem _root_.solution {X ι : Type} [Fintype ι] (Y : Finset X) (κa κw κb : X → X → ℂ)
    (hκ : KB.BlockPSD Y Y κa κw κb) (a w b : ι → X → X → ℂ) (hB : ∀ v, KB.BlockPSD Y Y (a v) (w v) (b v)) :
    ‖∑ p ∈ Y, ∑ q ∈ Y, κw p q * ∏ v, w v p q‖ ≤
      ((∑ p ∈ Y, ∑ q ∈ Y, κa p q * ∏ v, a v p q).re + (∑ p ∈ Y, ∑ q ∈ Y, κb p q * ∏ v, b v p q).re) / 2 := by
  let A' : Option ι → X → X → ℂ := fun o => match o with | none => κa | some v => a v
  let W' : Option ι → X → X → ℂ := fun o => match o with | none => κw | some v => w v
  let B' : Option ι → X → X → ℂ := fun o => match o with | none => κb | some v => b v
  have hB2 : ∀ o : Option ι, ∃ K : X ⊕ X → X ⊕ X → ℂ, TB.PSDOn (Y.disjSum Y) K ∧
      ∀ p q, K (.inl p) (.inl q) = A' o p q ∧ K (.inl p) (.inr q) = W' o p q ∧ K (.inr p) (.inr q) = B' o p q := by
    intro o
    rcases o with _ | v
    · exact ⟨_, hκ, fun p q => ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨_, hB v, fun p q => ⟨rfl, rfl, rfl⟩⟩
  choose K hKp hKv using hB2
  have hP := Formalism.FourierDecayAlt.P.schur_product (X ⊕ X) (Option ι) (Y.disjSum Y) K hKp
  have h2 := Formalism.FourierDecayAlt.P.JCx1.decay.psd_compress (Y.disjSum Y) (fun x y => ∏ o, K o x y) hP
    (fun _ : Fin 2 => Y) (fun j => if j = 0 then Sum.inl else Sum.inr) (by
      intro j h hh
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]; rw [Finset.inl_mem_disjSum]; exact hh
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]; rw [Finset.inr_mem_disjSum]; exact hh)
  obtain ⟨hcs, hA, hB'⟩ := Formalism.FourierDecayAlt.P.JCx1.decay.psd_two_cs _ h2
  simp only [Matrix.of_apply, Fintype.prod_option, Fin.isValue, one_ne_zero, ↓reduceIte, hKv, A', W', B']
    at hcs hA hB'
  set Wn := ∑ p ∈ Y, ∑ q ∈ Y, κw p q * ∏ v, w v p q
  set A := (∑ p ∈ Y, ∑ q ∈ Y, κa p q * ∏ v, a v p q).re
  set B := (∑ p ∈ Y, ∑ q ∈ Y, κb p q * ∏ v, b v p q).re
  have hW : ‖Wn‖ ^ 2 ≤ A * B := hcs
  have hA0 : 0 ≤ A := hA
  have hB0 : 0 ≤ B := hB'
  have hn := norm_nonneg Wn
  nlinarith [sq_nonneg (A - B), sq_nonneg (‖Wn‖ - (A + B) / 2)]
end Formalism.FourierDecayAlt.P.PBB
