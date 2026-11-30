-- Prove2me | solution 1 for FactorialHypergraph.rootCount_prod_primes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:53:36.620759+00:00
-- url     : https://prove2.me/submissions/36541769-2685-4da1-aca6-8ff2219387ac

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
import Theorems.hex_00.hex_0d.Thm_FactorialHypergraph_rootCount_mul_of_coprime
import Theorems.hex_f1.hex_c1.Thm_FactorialHypergraph_rootCount_one


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (S : Finset ℕ) (hS : ∀ ℓ ∈ S, Nat.Prime ℓ) :
    rootCount (∏ ℓ ∈ S, ℓ) = ∏ ℓ ∈ S, rootCount ℓ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rootCount_one]
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ ℓ ∈ S, Nat.Prime ℓ := fun ℓ hl => hS ℓ (Finset.mem_insert_of_mem hl)
    have hcop : Nat.Coprime p (∏ ℓ ∈ S, ℓ) := by
      refine Nat.Coprime.prod_right ?_
      intro ℓ hl
      exact (Nat.coprime_primes hp (hS' ℓ hl)).mpr (fun hcon => hpS (hcon ▸ hl))
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS,
      rootCount_mul_of_coprime hp.ne_zero (Finset.prod_pos (fun ℓ hl => (hS' ℓ hl).pos)).ne' hcop,
      ih hS']
end FactorialHypergraph
