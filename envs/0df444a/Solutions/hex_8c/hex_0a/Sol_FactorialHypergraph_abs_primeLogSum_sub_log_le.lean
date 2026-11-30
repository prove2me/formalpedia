-- Prove2me | solution 1 for FactorialHypergraph.abs_primeLogSum_sub_log_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:25:20.831456+00:00
-- url     : https://prove2.me/submissions/6183f16c-f77c-42cc-b605-95ad883d278f

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_a7.hex_fe.Thm_FactorialHypergraph_MertensSecond_sum_vonMangoldt_div_ge
import Theorems.hex_f6.hex_bc.Thm_FactorialHypergraph_sum_sdiff_vonMangoldt_div_le
import Theorems.hex_37.hex_bc.Thm_FactorialHypergraph_vonMangoldt_sum_split
import Theorems.hex_6d.hex_63.Thm_FactorialHypergraph_sum_log_div_mul_pred_bounded
import Theorems.hex_68.hex_08.Thm_FactorialHypergraph_sum_vonMangoldt_div_le


set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → |primeLogSum N - Real.log N| ≤ C := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := sum_log_div_mul_pred_bounded
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨1 + C₂ + Real.log 4 + 4, by linarith, ?_⟩
  intro N hN
  have hsplit := vonMangoldt_sum_split N
  have hlow := sum_vonMangoldt_div_ge hN
  have hup := sum_vonMangoldt_div_le hN
  have htail := sum_sdiff_vonMangoldt_div_le N
  have hC := hC₂ N
  have htail0 : 0 ≤ ∑ n ∈ (Finset.Icc 1 N) \ primesLE N, vonMangoldt n / n := by
    refine Finset.sum_nonneg fun n _ => ?_
    have := vonMangoldt_nonneg (n := n)
    positivity
  rw [abs_le]
  constructor <;> linarith
end FactorialHypergraph
