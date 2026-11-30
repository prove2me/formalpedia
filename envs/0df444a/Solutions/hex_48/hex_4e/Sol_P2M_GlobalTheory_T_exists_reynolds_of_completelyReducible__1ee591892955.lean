-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_reynolds_of_completelyReducible__1ee591892955
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:13:12.023278+00:00
-- url     : https://prove2.me/submissions/73cc7567-01d1-4fe0-9aab-0cf6e134a375

import Mathlib
import Definitions.hex_62.hex_01.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsReynoldsOfCompletelyReducible
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_02.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsReynoldsOfCompletelyReducibleStatement
import Theorems.hex_12.hex_98.Thm_GlobalTheory_ClassFin_exists_reynolds_of_completelyReducible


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
theorem _root_.solution : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (S : Set (V →ₗ[ℂ] V)), (∀ U : Submodule ℂ V, (∀ s ∈ S, ∀ v ∈ U, s v ∈ U) → ∃ U' : Submodule ℂ V, (∀ s ∈ S, ∀ v ∈ U', s v ∈ U') ∧ IsCompl U U') → ∃ Rey : V →ₗ[ℂ] V, (∀ v, ∀ s ∈ S, s (Rey v) = Rey v) ∧ (∀ v, (∀ s ∈ S, s v = v) → Rey v = v) ∧ (∀ v, ∀ s ∈ S, Rey (s v) = Rey v) ∧ (∀ v, v - Rey v ∈ Submodule.span ℂ {x | ∃ s ∈ S, ∃ w, x = s w - w}) ∧ (∀ T : V →ₗ[ℂ] V, (∀ s ∈ S, ∀ v, T (s v) = s (T v)) → ∀ v, Rey (T v) = T (Rey v)) ∧ ∀ U : Submodule ℂ V, (∀ s ∈ S, ∀ v ∈ U, s v ∈ U) → ∀ v ∈ U, Rey v ∈ U := by
  first | exact @GlobalTheory.ClassFin.exists_reynolds_of_completelyReducible | exact GlobalTheory.ClassFin.exists_reynolds_of_completelyReducible | (intros; apply GlobalTheory.ClassFin.exists_reynolds_of_completelyReducible <;> assumption)
end _root_.GlobalTheory.T
