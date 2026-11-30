-- Prove2me | solution 1 for FactorialHypergraph.squarefree_prod_primes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:48:41.688112+00:00
-- url     : https://prove2.me/submissions/239aca82-b8ad-4ae1-b260-2582e9630540

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {P : Finset ℕ} (hP : ∀ ℓ ∈ P, Nat.Prime ℓ) :
    Squarefree (∏ ℓ ∈ P, ℓ) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p S)
    have hS : ∀ ℓ ∈ S, Nat.Prime ℓ := fun ℓ hl => hP ℓ (Finset.mem_insert_of_mem hl)
    rw [Finset.prod_insert hpS]
    refine (Nat.squarefree_mul_iff).mpr ⟨?_, hp.squarefree, ih hS⟩
    refine Nat.Coprime.prod_right ?_
    intro ℓ hl
    exact (Nat.coprime_primes hp (hS ℓ hl)).mpr (fun h => hpS (h ▸ hl))
end FactorialHypergraph
