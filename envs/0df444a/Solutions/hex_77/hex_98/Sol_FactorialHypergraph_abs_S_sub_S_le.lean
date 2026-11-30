-- Prove2me | solution 1 for FactorialHypergraph.abs_S_sub_S_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:54:36.444318+00:00
-- url     : https://prove2.me/submissions/5610e8ce-0eeb-4b98-ad6e-e837ca9fb261

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Theorems.hex_eb.hex_3e.Thm_FactorialHypergraph_abs_sum_chi5_Ioc_le
import Theorems.hex_6f.hex_9d.Thm_FactorialHypergraph_abs_sum_mul_le_of_antitone


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    |S N - S M| ≤ 2 / (M + 1) := by
  have hIcc : ∀ k : ℕ, Finset.Icc 1 k = Finset.Ioc 0 k := fun _ => rfl
  have hsplit : S N - S M = ∑ n ∈ Finset.Ioc M N, chi5 n * (1 / (n : ℝ)) := by
    rw [S, S, hIcc N, hIcc M, ← Finset.sum_Ioc_consecutive (fun n => chi5 n / (n : ℝ))
      (Nat.zero_le M) hMN]
    simp only [mul_one_div]
    ring
  rw [hsplit]
  have h := abs_sum_mul_le_of_antitone (c := chi5) (f := fun n : ℕ => 1 / (n : ℝ))
    (B := 2) (M := M) (N := N) (fun m => abs_sum_chi5_Ioc_le M m)
    (fun n _ => by positivity)
    (fun n hn => by
      have hn0 : (0 : ℝ) < n := by
        have : 0 < n := by omega
        exact_mod_cast this
      push_cast
      rw [div_le_div_iff₀ (by linarith) hn0]
      linarith)
  simpa only [div_eq_mul_inv, one_mul, Nat.cast_add, Nat.cast_one] using h
end FactorialHypergraph
