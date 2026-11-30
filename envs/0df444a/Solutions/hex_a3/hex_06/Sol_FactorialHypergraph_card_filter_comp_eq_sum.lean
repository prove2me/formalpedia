-- Prove2me | solution 1 for FactorialHypergraph.card_filter_comp_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:04.564128+00:00
-- url     : https://prove2.me/submissions/2e308447-75be-4fe4-970c-86b62db1d979

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (s : Finset ℕ) (f : ℕ → ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ((s.filter (fun t => Q (f t))).card : ℝ)
      = ∑ n ∈ (s.image f).filter Q, ((s.filter (fun t => f t = n)).card : ℝ) := by
  classical
  have hmem : Set.MapsTo f ↑(s.filter (fun t => Q (f t))) ↑((s.image f).filter Q) := by
    intro t ht
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_image] at ht ⊢
    exact ⟨⟨t, ht.1, rfl⟩, ht.2⟩
  rw [← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise hmem]
  congr 1
  refine Finset.sum_congr rfl (fun n hn => ?_)
  congr 1
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨ht, -⟩, hft⟩; exact ⟨ht, hft⟩
  · rintro ⟨ht, hft⟩
    refine ⟨⟨ht, ?_⟩, hft⟩
    have := (Finset.mem_filter.mp hn).2
    rwa [← hft] at this
end FactorialHypergraph
