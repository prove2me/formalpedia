-- Prove2me | solution 1 for GlobalTheory.T.psi_determinant_eigen_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:27:48.24419+00:00
-- url     : https://prove2.me/submissions/ea4b0712-1394-41fe-a3a4-49300d530c29

import Mathlib
import Definitions.hex_1d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantEigenProperty
import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_bf.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantEigenPropertyStatement
import Theorems.hex_1d.hex_58.Thm_GlobalTheory_DetInv_lead_valuation_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ (ψ : RL p O Λ →+* RL p O Λ), IsPsi ψ → ∀ (N : ℕ) (Δ Δ' : RL p O Λ) (a : (Λ →+* O) → ℕ) (c : (Λ →+* O) → C) (c' : (Λ →+* O) → C), IsDetElt ε ψ N Δ → IsDetElt ε ψ N Δ' → HasOrders C ε N Δ a c → HasOrders C ε N Δ' a c' → ∀ τ, v (c τ) = v (c' τ) := by
  first | exact @GlobalTheory.DetInv.lead_valuation_eq | exact GlobalTheory.DetInv.lead_valuation_eq | (intros; apply GlobalTheory.DetInv.lead_valuation_eq <;> assumption)
end _root_.GlobalTheory.T
