-- Prove2me | solution 1 for GlobalTheory.T.exists_div_mem_adjoin_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:32:29.417408+00:00
-- url     : https://prove2.me/submissions/0bf593c7-1989-4e07-a87e-0ab9a9087513

import Mathlib
import Definitions.hex_85.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemAdjoinDivOfFixed
import Definitions.hex_95.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemAdjoinDivOfFixedStatement
import Theorems.hex_bc.hex_ea.Thm_GlobalTheory_mem_adjoin_div_of_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R Ω : Type) [CommRing R] [Nontrivial R] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra R Ω] [Algebra.IsAlgebraic R Ω], Function.Injective (algebraMap R Ω) → ∀ (S : Set Ω) (x : Ω), (∀ g : Ω ≃ₐ[R] Ω, (∀ s ∈ S, g s = s) → g x = x) → ∃ b ∈ Algebra.adjoin R S, ∃ c ∈ Algebra.adjoin R S, c ≠ 0 ∧ x = b / c := by
  first | exact @GlobalTheory.mem_adjoin_div_of_fixed | exact GlobalTheory.mem_adjoin_div_of_fixed | (intros; apply GlobalTheory.mem_adjoin_div_of_fixed <;> assumption)
end _root_.GlobalTheory.T
