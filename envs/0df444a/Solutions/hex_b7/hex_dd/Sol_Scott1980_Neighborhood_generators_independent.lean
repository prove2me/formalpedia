-- Prove2me | solution 1 for Scott1980.Neighborhood.generators_independent
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T23:18:55.3533+00:00
-- url     : https://prove2.me/submissions/0a0c1e1d-436a-4613-a64f-f4a7dacf6f60

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

private lemma testBit_bitmaskOf_aux (s : Finset ℕ) (i : ℕ) :
    (bitmaskOf s).testBit i = true ↔ i ∈ s := by
  unfold bitmaskOf
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]

theorem solution (s : Finset ℕ) (ε : ℕ → Bool) :
    (⋂ i ∈ s, if ε i then generator i else (generator i)ᶜ).Nonempty := by
  classical
  refine ⟨bitmaskOf (s.filter (fun i => ε i)), ?_⟩
  simp only [Set.mem_iInter]
  intro i hi
  cases hε : ε i <;>
    simp [generator, testBit_bitmaskOf_aux, Finset.mem_filter, hi, hε]
