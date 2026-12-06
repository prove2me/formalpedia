-- Prove2me | solution 2 for GlobalTheory.T.localSign_kernel_charFactor_conj_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T23:25:09.964132+00:00
-- url     : https://prove2.me/submissions/d7f5442d-0c0d-473d-8c7f-8cce3f227f87

import Mathlib
import Definitions.hex_f7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSignKernelCharFactorConjInvariant
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_6b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSignKernelCharFactorConjInvariantStatement
import Theorems.hex_bc.hex_d2.Thm_GlobalTheory_BCT_kapSign_conj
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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E),
    (∀ x, Valued.v (cj w x) = Valued.v x) →
    ∀ (Q₁ : (w.adicCompletion E)[X]) (γ g : UL n w), kapSign n w Q₁ (g⁻¹ * γ * g).1 = kapSign n w Q₁ γ.1 := by
  first | exact @GlobalTheory.BCT.kapSign_conj | exact GlobalTheory.BCT.kapSign_conj | (intros; apply GlobalTheory.BCT.kapSign_conj <;> assumption)
end _root_.GlobalTheory.T
