-- Prove2me | solution 1 for FactorialHypergraph.card_complement_pairs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:56:32.62751+00:00
-- url     : https://prove2.me/submissions/e239571e-3753-4afe-bd53-cb232d25d429

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
import Theorems.hex_f8.hex_c5.Thm_FactorialHypergraph_mem_V


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {L : ℕ} (I : Finset ℕ)
    (hI : ∀ i ∈ I, 2 ≤ i ∧ i + 2 ≤ L)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → i + 2 ≠ j ∧ j + 2 ≠ i) :
    ((V L) \ (I.biUnion (fun i => ({i, i + 2} : Finset ℕ)))).card + 2 * I.card = L - 1 := by
  classical
  set B : Finset ℕ := I.biUnion (fun i => ({i, i + 2} : Finset ℕ)) with hB
  have hsub : B ⊆ V L := by
    intro x hx
    rw [hB, Finset.mem_biUnion] at hx
    obtain ⟨i, hi, hx⟩ := hx
    obtain ⟨h1, h2⟩ := hI i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_V.mpr (by omega)
  have hcardB : B.card = 2 * I.card := by
    rw [hB, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun i _ => by
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton])]
      simp [Finset.sum_const, mul_comm]
    · intro i hi j hj hij
      obtain ⟨h1, h2⟩ := hdisj i hi j hj hij
      simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
      rintro a (rfl | rfl) <;> push_neg <;> omega
  have hVcard : (V L).card = L - 1 := by simp [V, Nat.card_Icc]
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  rw [hVcard, hcardB] at hadd
  omega
end FactorialHypergraph
