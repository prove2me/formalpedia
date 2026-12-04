-- Prove2me | solution 1 for GlobalTheory.T.exists_conj_integral_galoisRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:40:35.864576+00:00
-- url     : https://prove2.me/submissions/61f04e0d-e3de-4ffd-a19d-ce9c986acd15

import Mathlib
import Definitions.hex_12.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjIntegralGaloisRep
import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_d5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjIntegralGaloisRepStatement
import Theorems.hex_49.hex_45.Thm_GlobalTheory_GalIntegral_exists_conj_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.ExpFrame Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N ReciprocityTheory.Gal Formalism.ConjugateSelfDual Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (n : ℕ) (LL : FinExt l) (r : G E Ω →* GL (Fin n) (PadicAlgCl l)), Continuous r → (∀ g i j, (r g : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j ∈ LL.1) → ∃ A : GL (Fin n) (PadicAlgCl l), (∀ i j, (A : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j ∈ LL.1) ∧ (∀ i j, ((A⁻¹ : GL (Fin n) (PadicAlgCl l)) : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j ∈ LL.1) ∧ ∀ g i j, ‖((A⁻¹ * r g * A : GL (Fin n) (PadicAlgCl l)) : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j‖ ≤ 1 := by
  first | exact @GlobalTheory.GalIntegral.exists_conj_integral | exact GlobalTheory.GalIntegral.exists_conj_integral | (intros; apply GlobalTheory.GalIntegral.exists_conj_integral <;> assumption)
end _root_.GlobalTheory.T
