-- Prove2me | solution 1 for FactorialHypergraph.abs_sum_chi5_div_primes_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:39:27.303485+00:00
-- url     : https://prove2.me/submissions/42f63a3f-5552-46a3-b455-fc5fb264f215

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_da.hex_de.Thm_FactorialHypergraph_abs_primeChiLogSum_le
import Theorems.hex_ac.hex_09.Thm_FactorialHypergraph_sum_cChi
import Theorems.hex_36.hex_57.Thm_FactorialHypergraph_invLog_nonneg
import Theorems.hex_0f.hex_85.Thm_FactorialHypergraph_invLog_antitone
import Theorems.hex_44.hex_99.Thm_FactorialHypergraph_sum_cChi_invLog
import Theorems.hex_6f.hex_9d.Thm_FactorialHypergraph_abs_sum_mul_le_of_antitone


set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, |∑ p ∈ primesLE N, chi5 p / p| ≤ C := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := abs_primeChiLogSum_le
  refine ⟨C₁ * invLog 2, by
    have : (0 : ℝ) ≤ invLog 2 := invLog_nonneg (le_refl 2)
    positivity, ?_⟩
  intro N
  rw [← sum_cChi_invLog N]
  refine abs_sum_mul_le_of_antitone (B := C₁) ?_ ?_ ?_
  · intro m
    rw [sum_cChi m]
    exact hC₁ m
  · intro n hn
    exact invLog_nonneg (by omega)
  · intro n hn
    exact invLog_antitone (by omega)
end FactorialHypergraph
