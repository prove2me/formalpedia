-- Prove2me | solution 1 for GlobalTheory.T.exists_linear_system_maximalDegree_factorization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:53:47.046502+00:00
-- url     : https://prove2.me/submissions/e760c5de-5abc-4408-8cfa-86f0fda621c6

import Mathlib
import Definitions.hex_e0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLinearSystemMaximalDegreeFactorization
import Definitions.hex_01.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLinearSystemMaximalDegreeFactorizationStatement
import Theorems.hex_5b.hex_fb.Thm_GlobalTheory_linear_system_setup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] [Module.Finite k[X] A] [Module.Free k[X] A] (N : ℕ) (P₀ : Ideal A), 1 ≤ N → P₀.IsMaximal → ∃ (r : ℕ) (V : Submodule k A) (D : Ideal A) (Q : Fin r → Ideal A) (f₀ : A), (FiniteDimensional k V ∧ (∀ v ∈ V, v ∈ D) ∧ (∀ i, (Q i).IsMaximal) ∧ Function.Injective Q ∧ (∀ i, Q i ≠ P₀) ∧ (∀ i, ¬ D ≤ Q i) ∧ ¬ D ≤ P₀ ∧ f₀ ∈ V ∧ f₀ ≠ 0 ∧ Ideal.span {f₀} = P₀ * D * ∏ i, Q i ^ N ∧ (∀ u : A, ∃ v ∈ V, u - v ∈ P₀ * ∏ i, Q i ^ (N - 1))) ∧ (∀ f ∈ V, f ≠ 0 → Module.finrank k (A ⧸ Ideal.span {f}) ≤ Module.finrank k (A ⧸ Ideal.span {f₀})) := by
  first | exact @GlobalTheory.linear_system_setup | exact GlobalTheory.linear_system_setup | (intros; apply GlobalTheory.linear_system_setup <;> assumption)
end _root_.GlobalTheory.T
