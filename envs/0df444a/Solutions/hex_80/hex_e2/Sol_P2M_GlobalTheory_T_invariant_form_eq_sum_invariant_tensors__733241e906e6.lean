-- Prove2me | solution 1 for P2M_GlobalTheory_T_invariant_form_eq_sum_invariant_tensors__733241e906e6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:53:35.425779+00:00
-- url     : https://prove2.me/submissions/6f26b2d4-ba4b-4331-8496-f93284409147

import Mathlib
import Definitions.hex_50.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_InvariantFormEqSumInvariantTensors
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_InvariantFormEqSumInvariantTensorsStatement
import Theorems.hex_5c.hex_ea.Thm_GlobalTheory_ClassFin_invariant_form_eq_sum_invariant_tensors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), IsPre Γ → SS Γ → ∀ (n : ℕ) (F : MvPolynomial (ι × ι) ℂ), IsInv Γ F → F.IsHomogeneous n → ∃ l : (Fin n → ι) → (Fin n → ι) → ℂ, (∀ b, ∀ g ∈ Γ, l b ᵥ* tpow n g = l b) ∧ ∀ y : Matrix ι ι ℂ, evC F y = ∑ b, (l b ᵥ* tpow n y) b := by
  first | exact @GlobalTheory.ClassFin.invariant_form_eq_sum_invariant_tensors | exact GlobalTheory.ClassFin.invariant_form_eq_sum_invariant_tensors | (intros; apply GlobalTheory.ClassFin.invariant_form_eq_sum_invariant_tensors <;> assumption)
end _root_.GlobalTheory.T
