-- Prove2me | solution 1 for GlobalTheory.T.integral_combination_gl_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:34:21.273463+00:00
-- url     : https://prove2.me/submissions/2d103a96-19d1-413d-87f1-006ea9366e8f

import Mathlib
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice
import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_59.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLatticeStatement
import Theorems.hex_4c.hex_f7.Thm_GlobalTheory_SBInvSpan_span_translates_of_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ),
    (∀ (X : Matrix (Fin n) (Fin d) k) (c : k), c ≠ 0 → ∃ h : GL (Fin d) k, ∀ Y : Matrix (Fin n) (Fin d) k,
      (∃ (A : Matrix (Fin n) (Fin n) k) (B : Matrix (Fin n) (Fin d) k), (∀ i j, A i j ∈ 𝒪[k]) ∧ (∀ i j, B i j ∈ 𝒪[k]) ∧ Y = A * X + c • B) ↔
        ∀ i j, (Y * (h : Matrix (Fin d) (Fin d) k)) i j ∈ 𝒪[k]) →
    ∀ K : Subgroup (GL (Fin n) k), IsOpen (K : Set (GL (Fin n) k)) →
    ∃ A : Set (Matrix (Fin n) (Fin d) k → ℂ), A.Finite ∧ (∀ a ∈ A, a ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin d) k)) ∧
      ∀ φ ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin d) k), (∀ g ∈ K, ∀ Y, φ ((g : Matrix (Fin n) (Fin n) k) * Y) = φ Y) →
        φ ∈ Submodule.span ℂ {χ : Matrix (Fin n) (Fin d) k → ℂ | ∃ a ∈ A, ∃ h : GL (Fin d) k, χ = fun Y => a (Y * (h : Matrix (Fin d) (Fin d) k))} := by
  first | exact @GlobalTheory.SBInvSpan.span_translates_of_invariant | exact GlobalTheory.SBInvSpan.span_translates_of_invariant | (intros; apply GlobalTheory.SBInvSpan.span_translates_of_invariant <;> assumption)
end _root_.GlobalTheory.T
