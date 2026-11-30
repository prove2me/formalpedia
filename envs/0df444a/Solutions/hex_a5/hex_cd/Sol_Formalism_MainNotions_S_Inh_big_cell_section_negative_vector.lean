-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.big_cell_section_negative_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:20:03.92343+00:00
-- url     : https://prove2.me/submissions/e7694e70-33a8-4d60-87c2-5b27711f5282

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_4d.hex_fb.Thm_Formalism_MainNotions_S_Inh_hermitian_norm_negative_vector_eq_one
import Theorems.hex_d1.hex_4b.Thm_Formalism_MainNotions_S_Inh_definite_part_negative_vector
import Theorems.hex_c7.hex_49.Thm_Formalism_MainNotions_S_Inh_signature_form_block_decomposition
import Theorems.hex_26.hex_57.Thm_Formalism_MainNotions_S_Inh_hyperbolic_element_contDiffOn
import Theorems.hex_f4.hex_1e.Thm_Formalism_MainNotions_S_Inh_hyperbolic_element_preserves_form
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (k0 r : ℕ) : IsSection (k0 + 1) r (negativeBasisVector k0 r) (negativeBasisVector k0 r) (bigCellSectionMatrix k0) := by
  unfold IsSection
  rw [hermitian_norm_negative_vector_eq_one, definite_part_negative_vector]
  simp only [mul_one]
  refine ⟨?_, ?_⟩
  · intro i j
    simp only [bigCellSectionMatrix, Matrix.submatrix_apply]
    generalize (finSumFinEquiv (m := k0) (n := 2)).symm i = a
    generalize (finSumFinEquiv (m := k0) (n := 2)).symm j = b
    rcases a with a | a <;> rcases b with b | b
    · simp only [Matrix.fromBlocks_apply₁₁]; exact contDiffOn_const
    · simp only [Matrix.fromBlocks_apply₁₂]; exact contDiffOn_const
    · simp only [Matrix.fromBlocks_apply₂₁]; exact contDiffOn_const
    · simp only [Matrix.fromBlocks_apply₂₂]; exact hyperbolic_element_contDiffOn a b
  · intro ζ hζ
    constructor
    · rw [signature_form_block_decomposition, bigCellSectionMatrix, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [hyperbolic_element_preserves_form ζ hζ]
    · have hl : (finSumFinEquiv (m := k0) (n := 2)).symm (Fin.last (k0 + 1)) = Sum.inr 1 := by
        rw [Equiv.symm_apply_eq]
        simp [Fin.ext_iff]
      have h1 : bigCellSectionMatrix k0 ζ *ᵥ bvec (Fin.last (k0 + 1)) = fun i => bigCellSectionMatrix k0 ζ i (Fin.last (k0 + 1)) := by
        funext i
        simp [bvec, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [h1]
      simp [herm, bvec, dotProduct, Pi.single_apply, Matrix.mulVec, Hb, Matrix.diagonal_apply, bigCellSectionMatrix, hl, hyperbolicU11Element]
      rw [Finset.sum_eq_single (Fin.last (k0 + 1))]
      · simp [hl]
      · intro b _ hb; simp [hb]
      · simp
end Formalism.MainNotions.S.Inh
