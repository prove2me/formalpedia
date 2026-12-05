-- Prove2me | solution 1 for GlobalTheory.T.heckeOperator_testFamily_preserves_level_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T23:44:32.553337+00:00
-- url     : https://prove2.me/submissions/6ad94c5f-1ddd-4033-84d2-c3b6bf7d4f0d

import Mathlib
import Definitions.hex_af.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorTestFamilyPreservesLevelForms
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_82.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorTestFamilyPreservesLevelFormsStatement
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_fe.hex_36.Thm_GlobalTheory_BCT_hop_mem_inf_fixed
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (S : Set (Pl E)), IsSection S → ∀ (K' : ∀ w : Pl E, Subgroup (UL n w)), IsLevelFam (fun w : Pl E => MonoidHom.id (UL n w)) (KL n) K' → ∀ f : ∀ w : Pl E, UL n w → ℂ, IsTest (KL n) K' f → ∀ π : Submodule ℂ (UA E n → ℂ), IsAutRepU π → ∀ v ∈ π ⊓ fixed (RF E n) (globLev S K'), hop S K' f v ∈ π ⊓ fixed (RF E n) (globLev S K') := by
  first | exact @GlobalTheory.BCT.hop_mem_inf_fixed | exact GlobalTheory.BCT.hop_mem_inf_fixed | (intros; apply GlobalTheory.BCT.hop_mem_inf_fixed <;> assumption)
end _root_.GlobalTheory.T
