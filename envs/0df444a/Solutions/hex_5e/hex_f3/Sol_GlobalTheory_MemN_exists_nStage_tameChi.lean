-- Prove2me | solution 1 for GlobalTheory.MemN.exists_nStage_tameChi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:18:02.749824+00:00
-- url     : https://prove2.me/submissions/dfe4e04d-780b-472f-b834-e59d9f9f4ab9

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalStageNonemptyStatement
import Definitions.hex_6b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedDataCharacterStatement
import Definitions.hex_9d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistEmptyLocalStatement
import Definitions.hex_b6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphicUnipotentLabelsStatement
import Definitions.hex_88.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeNonemptyStatement
import Definitions.hex_49.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentThetaDataStatement
import Definitions.hex_77.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficientsStatement
import Definitions.hex_3c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitsOrderOfEq
import Theorems.hex_1d.hex_3b.Thm_GlobalTheory_MemN_exists_units_orderOf_eq
import Theorems.hex_fa.hex_71.Thm_GlobalTheory_MemN_goodChi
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
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Df
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.MemN
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
theorem solution :
    ∀ (B : Base) (C : Cols B) (W : RowsRest B C), StandIn W → ∃ N : NStage B C W, IsEmpty N.nd.Loc ∧
      ∀ (k : Fin 2) (v : N.nd.PlG k), ∃ w : (ZMod (B.host.g k))ˣ, orderOf w = B.host.g k - 1 ∧
        ∀ j : Fin B.R.m, N.nd.chiT k v j = w ^ (2 * (j.1 + 1)) := by
  intro B C W hS
  choose w hw using fun k : Fin 2 => exists_units_orderOf_eq (B.host.g k) (B.host.g_prime k)
  let χ : Chi B.toPre := fun k _ j => w k ^ (2 * (j.1 + 1))
  have heta : ∀ j w, 1 ≤ j → j ≤ B.R.m → W.etaJ j w = 0 := fun j w _ _ => hS.eta j w
  have hgood : GoodChi B.toPre χ ∨ ((∀ μ, W.eOp μ = 0) ∧ ∀ μ j, W.eMt μ j = 0) := Or.inl (goodChi B.toPre χ)
  obtain ⟨L⟩ := GlobalTheory.T.local_stage_nonempty
  obtain ⟨nd, hE, hχ, -⟩ := GlobalTheory.T.exists_unramified_data_character B C W χ hS.sha
  obtain ⟨tw, hT⟩ := GlobalTheory.T.exists_twist_empty_local B C W nd hE
  obtain ⟨A, hlab, hine⟩ := GlobalTheory.T.exists_automorphic_unipotent_labels B C W nd hE
  obtain ⟨bc⟩ := GlobalTheory.T.base_change_nonempty B.R B.host W.what₂ nd A hE
  obtain ⟨T, hT0, hy⟩ := GlobalTheory.T.exists_types_idempotent_coefficients B C W χ nd A hE hχ hlab hine hgood
  choose e he using hy
  obtain ⟨Y, hY, ⟨th⟩⟩ := GlobalTheory.T.exists_exponent_theta_data B C W nd tw hT e
  obtain ⟨eq, heq⟩ := hχ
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
            etaJ_tie := fun j w h1 h2 => by
              rw [heta j w h1 h2]
              exact (Finset.sum_eq_zero fun i _ => hE.elim i).symm }, hE, ?_⟩
  intro k v
  refine ⟨w k, hw k, fun j => ?_⟩
  show nd.chiT k v j = _
  rw [heq k v]
