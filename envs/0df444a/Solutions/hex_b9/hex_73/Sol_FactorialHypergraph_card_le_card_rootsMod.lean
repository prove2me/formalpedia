-- Prove2me | solution 1 for FactorialHypergraph.card_le_card_rootsMod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:39:20.265373+00:00
-- url     : https://prove2.me/submissions/112f37b1-7b8a-4d7f-ba80-8ab6ea0226fc

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Theorems.hex_b5.hex_ee.Thm_FactorialHypergraph_fq_unique_lift

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p a : ℕ} [Fact p.Prime] (hp5 : p ≠ 5) (ha : 1 ≤ a)
    (s : Finset ℕ) (hincong : ∀ i ∈ s, ∀ j ∈ s, i ≡ j [MOD p ^ a] → i = j)
    (hdvd : ∀ i ∈ s, p ^ a ∣ fq i) : s.card ≤ (rootsMod p).card := by
  classical
  have hp' : Nat.Prime p := Fact.out
  refine Finset.card_le_card_of_injOn (t := rootsMod p) (fun i : ℕ => (i : ZMod p)) ?_ ?_
  · intro i hi
    have hi' : i ∈ s := Finset.mem_coe.mp hi
    have hpi : p ∣ fq i := dvd_trans (dvd_pow_self p (by omega)) (hdvd i hi')
    have h0 : ((fq i : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpi
    rw [fq] at h0
    push_cast at h0
    simp only [Finset.mem_coe, rootsMod, Finset.mem_filter, Finset.mem_univ, true_and]
    linear_combination h0
  · intro i hi j hj hij
    have hi' : i ∈ s := Finset.mem_coe.mp hi
    have hj' : j ∈ s := Finset.mem_coe.mp hj
    have h1 : i ≡ j [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hij
    exact hincong i hi' j hj' (fq_unique_lift hp' hp5 ha (hdvd i hi') (hdvd j hj') h1)
end FactorialHypergraph
