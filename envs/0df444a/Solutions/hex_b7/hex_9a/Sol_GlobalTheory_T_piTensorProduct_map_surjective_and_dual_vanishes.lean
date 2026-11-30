-- Prove2me | solution 1 for GlobalTheory.T.piTensorProduct_map_surjective_and_dual_vanishes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:33:16.427302+00:00
-- url     : https://prove2.me/submissions/581b6ecb-c645-4110-a560-236ac118498b

import Mathlib
import Definitions.hex_73.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiTensorMapSurjectiveAndKer
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_10.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiTensorMapSurjectiveAndKerStatement
import Theorems.hex_49.hex_ac.Thm_GlobalTheory_TensorKernel_piTensor_map_surjective_and_ker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A B : ι → Type) [∀ τ, AddCommGroup (A τ)] [∀ τ, Module ℂ (A τ)] [∀ τ, AddCommGroup (B τ)] [∀ τ, Module ℂ (B τ)] (π : ∀ τ, A τ →ₗ[ℂ] B τ), (∀ τ, Function.Surjective (π τ)) → Function.Surjective (PiTensorProduct.map π) ∧ ∀ l : Module.Dual ℂ (⨂[ℂ] τ, A τ), (∀ (τ : ι) (x : ∀ σ, A σ), π τ (x τ) = 0 → l (PiTensorProduct.tprod ℂ x) = 0) → ∀ z, PiTensorProduct.map π z = 0 → l z = 0 := by
  first | exact @GlobalTheory.TensorKernel.piTensor_map_surjective_and_ker | exact GlobalTheory.TensorKernel.piTensor_map_surjective_and_ker | (intros; apply GlobalTheory.TensorKernel.piTensor_map_surjective_and_ker <;> assumption)
end _root_.GlobalTheory.T
