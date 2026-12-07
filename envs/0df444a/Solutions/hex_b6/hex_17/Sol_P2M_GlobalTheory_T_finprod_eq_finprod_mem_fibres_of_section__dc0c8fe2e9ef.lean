-- Prove2me | solution 1 for P2M_GlobalTheory_T_finprod_eq_finprod_mem_fibres_of_section__dc0c8fe2e9ef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:08:39.613614+00:00
-- url     : https://prove2.me/submissions/e63bcf2d-00a8-443d-9188-a6930bdc38c9

import Mathlib
import Definitions.hex_c3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodEqFinprodMemFibresOfSection
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodEqFinprodMemFibresOfSectionStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_6c.hex_2e.Thm_GlobalTheory_finprod_eq_finprod_mem_fibres_of_section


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
theorem _root_.solution : ∀ {α γ M : Type} [CommMonoid M] (p : α → γ) (S : Set α) (f : α → M), (∀ x, ∃! s, s ∈ S ∧ p s = p x) → (Function.mulSupport f).Finite → ∏ᶠ x, f x = ∏ᶠ s ∈ S, ∏ᶠ x ∈ {x | p x = p s}, f x := by
  first | exact @GlobalTheory.finprod_eq_finprod_mem_fibres_of_section | exact GlobalTheory.finprod_eq_finprod_mem_fibres_of_section | (intros; apply GlobalTheory.finprod_eq_finprod_mem_fibres_of_section <;> assumption)
end _root_.GlobalTheory.T
