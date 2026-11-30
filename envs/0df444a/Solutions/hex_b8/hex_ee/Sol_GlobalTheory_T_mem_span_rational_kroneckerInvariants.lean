-- Prove2me | solution 1 for GlobalTheory.T.mem_span_rational_kroneckerInvariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:46:09.219407+00:00
-- url     : https://prove2.me/submissions/8b645c39-f9d0-4beb-8cda-40886163b11c

import Mathlib
import Definitions.hex_94.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemSpanRationalKroneckerInvariants
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_f8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemSpanRationalKroneckerInvariantsStatement
import Theorems.hex_8e.hex_87.Thm_GlobalTheory_ClassFin_RationalInvariants_mem_span_rational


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
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), (∀ σ : ℂ ≃+* ℂ, ∀ g ∈ Γ, g.map σ ∈ Γ) → ∀ (n : ℕ) (l : (Fin n → ι) → ℂ), (∀ g ∈ Γ, l ᵥ* tpow n g = l) → l ∈ Submodule.span ℂ {μ : (Fin n → ι) → ℂ | (∀ g ∈ Γ, μ ᵥ* tpow n g = μ) ∧ ∀ a, ∃ q : ℚ, μ a = q} := by
  first | exact @GlobalTheory.ClassFin.RationalInvariants.mem_span_rational | exact GlobalTheory.ClassFin.RationalInvariants.mem_span_rational | (intros; apply GlobalTheory.ClassFin.RationalInvariants.mem_span_rational <;> assumption)
end _root_.GlobalTheory.T
