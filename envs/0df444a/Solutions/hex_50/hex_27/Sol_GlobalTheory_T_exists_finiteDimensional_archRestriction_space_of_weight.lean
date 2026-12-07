-- Prove2me | solution 1 for GlobalTheory.T.exists_finiteDimensional_archRestriction_space_of_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:23:36.794573+00:00
-- url     : https://prove2.me/submissions/c5def9db-9509-44c4-8713-eaeb91181171

import Mathlib
import Definitions.hex_a5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensionalArchRestrictionSpaceOfWei
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_39.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensionalArchRestrictionSpaceOfWeiStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_92.hex_58.Thm_GlobalTheory_DefU_CoefSp_coef_space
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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (lam : InfinitePlace E → DomWeight n), ∃ C : Submodule ℂ (infU E n → ℂ), FiniteDimensional ℂ C ∧ ∀ π : Submodule ℂ (UA E n → ℂ), IsAutRepU π → (∀ v, HasWeightAt π v.embedding (lam v)) → ∀ φ ∈ π, ∀ g : UA E n, (fun x : infU E n => φ (g * (x : UA E n))) ∈ C := by
  first | exact @GlobalTheory.DefU.CoefSp.coef_space | exact GlobalTheory.DefU.CoefSp.coef_space | (intros; apply GlobalTheory.DefU.CoefSp.coef_space <;> assumption)
end _root_.GlobalTheory.T
