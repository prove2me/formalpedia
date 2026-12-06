-- Prove2me | solution 1 for GlobalTheory.MemN.nonempty_nStage_provisional
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:05:48.787726+00:00
-- url     : https://prove2.me/submissions/1522ef3e-51d9-4cd3-a24f-8fe8e54411a9

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalStageNonemptyStatement
import Definitions.hex_6b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedDataCharacterStatement
import Definitions.hex_9d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistEmptyLocalStatement
import Definitions.hex_b6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphicUnipotentLabelsStatement
import Definitions.hex_88.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeNonemptyStatement
import Definitions.hex_49.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentThetaDataStatement
import Definitions.hex_77.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficientsStatement
import Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyNStageProvisional
import Theorems.hex_b4.hex_d6.Thm_GlobalTheory_T_base_change_nonempty
import Theorems.hex_20.hex_38.Thm_GlobalTheory_T_exists_automorphic_unipotent_labels
import Theorems.hex_38.hex_1d.Thm_GlobalTheory_T_exists_exponent_theta_data
import Theorems.hex_f2.hex_58.Thm_GlobalTheory_T_exists_twist_empty_local
import Theorems.hex_8a.hex_a2.Thm_GlobalTheory_T_exists_types_idempotent_coefficients
import Theorems.hex_5a.hex_61.Thm_GlobalTheory_T_exists_unramified_data_character
import Theorems.hex_de.hex_03.Thm_GlobalTheory_T_local_stage_nonempty
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.MemN
theorem solution :
    ∀ (B : Base) (C : Cols B) (W : RowsRest B C) (χ : Chi B.toPre), ShaOK B.toPre W.shaLen →
      (∀ j w, 1 ≤ j → j ≤ B.R.m → W.etaJ j w = 0) →
      (GoodChi B.toPre χ ∨ ((∀ μ, W.eOp μ = 0) ∧ ∀ μ j, W.eMt μ j = 0)) → Nonempty (NStage B C W) := by
  intro B C W χ hsha heta hgood
  obtain ⟨L⟩ := GlobalTheory.T.local_stage_nonempty
  obtain ⟨nd, hE, hχ, -⟩ := GlobalTheory.T.exists_unramified_data_character B C W χ hsha
  obtain ⟨tw, hT⟩ := GlobalTheory.T.exists_twist_empty_local B C W nd hE
  obtain ⟨A, hlab, hine⟩ := GlobalTheory.T.exists_automorphic_unipotent_labels B C W nd hE
  obtain ⟨bc⟩ := GlobalTheory.T.base_change_nonempty B.R B.host W.what₂ nd A hE
  obtain ⟨T, hT0, hy⟩ := GlobalTheory.T.exists_types_idempotent_coefficients B C W χ nd A hE hχ hlab hine hgood
  choose e he using hy
  obtain ⟨Y, hY, ⟨th⟩⟩ := GlobalTheory.T.exists_exponent_theta_data B C W nd tw hT e
  refine ⟨{ toLocStage := L
            nd := nd
            ntw := tw
            naut := A
            nbc := bc
            nexp := Y
            ntypes := T
            nStage_trivialCharacter_compat := hT0
            nStage_trivialCharacter_coeff_eq := fun g => by rw [hY]; exact he g
            nth := th
            nbr := fun i => hE.elim i
            nbr_ind := fun i => hE.elim i
            self_good := fun i => hE.elim i
            ntwbr := fun i => hT.elim i
            ntwbr_ind := fun i => hT.elim i
            loc_tie := fun i => hE.elim i
            bc_tie := fun i => hE.elim i
            rbar_tie := fun i => hE.elim i
            mtpar_tie := fun i => hE.elim i
            Z_tie := fun i => hE.elim i
            Zgood_tie := fun i => hE.elim i
            etaJ_tie := fun j w h1 h2 => ?_ }⟩
  rw [heta j w h1 h2]
  exact (Finset.sum_eq_zero fun i _ => hE.elim i).symm
