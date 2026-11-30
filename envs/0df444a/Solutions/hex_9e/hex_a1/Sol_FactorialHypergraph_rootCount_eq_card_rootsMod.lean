-- Prove2me | solution 1 for FactorialHypergraph.rootCount_eq_card_rootsMod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:46:20.900132+00:00
-- url     : https://prove2.me/submissions/f9551722-b97f-48e9-9be3-eda3a12c1413

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (p : ℕ) [Fact p.Prime] :
    rootCount p = (rootsMod p).card := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine Finset.card_bij (fun a _ => (a : ZMod p)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    simp only [rootsMod, Finset.mem_filter, Finset.mem_univ, true_and]
    have h0 : ((fq a : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ha.2
    rw [fq] at h0
    push_cast at h0
    linear_combination h0
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    have h := (ZMod.natCast_eq_natCast_iff' a b p).mp hab
    rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at h
  · intro x hx
    simp only [rootsMod, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨x.val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt x, ?_⟩
      have hzero : ((fq x.val : ℕ) : ZMod p) = 0 := by
        rw [fq]
        push_cast
        rw [ZMod.natCast_val, ZMod.cast_id]
        linear_combination hx
      exact (ZMod.natCast_eq_zero_iff _ _).mp hzero
    · simp [ZMod.natCast_val, ZMod.cast_id]
end FactorialHypergraph
