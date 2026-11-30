-- Prove2me | solution 1 for FactorialHypergraph.coprime_of_mem_sieveDivisors
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:29:15.858758+00:00
-- url     : https://prove2.me/submissions/d38c52c8-19e3-4ffd-bc8d-2486c7fdcdf3

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
import Theorems.hex_13.hex_b5.Thm_FactorialHypergraph_mem_sievePrimes


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m d : ℕ} {z : ℝ}
    (hd : d ∈ sieveDivisors (sievePrimes m z)) : Nat.Coprime d m ∧ 0 < d := by
  classical
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
  have hSsub : S ⊆ sievePrimes m z := Finset.mem_powerset.mp hS
  constructor
  · refine Nat.Coprime.prod_left ?_
    intro ℓ hl
    obtain ⟨-, hp, h10⟩ := mem_sievePrimes.mp (hSsub hl)
    refine (Nat.Prime.coprime_iff_not_dvd hp).mpr ?_
    intro hdvd
    exact h10 (Dvd.dvd.mul_left hdvd 10)
  · refine Finset.prod_pos (fun ℓ hl => ?_)
    exact (mem_sievePrimes.mp (hSsub hl)).2.1.pos
end FactorialHypergraph
