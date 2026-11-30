-- Prove2me | solution 1 for FactorialHypergraph.exists_prime_assignment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:29:58.884883+00:00
-- url     : https://prove2.me/submissions/67223b8f-d254-43a5-b7a1-288a11650031

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {L : ℕ} (U T : Finset ℕ)
    (hsupply : 2 * L ≤ (primesIn L ⌈20 * (L : ℝ) * Real.log L⌉₊).card)
    (hT : T.card ≤ L) (hU : U.card ≤ L) :
    ∃ r : ℕ → ℕ, (∀ k ∈ U, ∀ l ∈ U, k ≠ l → r k ≠ r l) ∧
      ∀ k ∈ U, r k ∈ primesIn L ⌈20 * (L : ℝ) * Real.log L⌉₊ ∧ r k ∉ T := by
  classical
  set P : Finset ℕ := primesIn L ⌈20 * (L : ℝ) * Real.log L⌉₊ with hPdef
  have hsub : U.card ≤ (P \ T).card := by
    have h := Finset.le_card_sdiff T P
    omega
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hsub
  have hUW : U.card = W.card := hWcard.symm
  set e := Finset.equivOfCardEq hUW with he
  refine ⟨fun k => if h : k ∈ U then ((e ⟨k, h⟩ : {x // x ∈ W}) : ℕ) else 0, ?_, ?_⟩
  · intro k hk l hl hkl hcon
    simp only [dif_pos hk, dif_pos hl] at hcon
    exact hkl (congrArg Subtype.val (e.injective (Subtype.ext hcon)))
  · intro k hk
    have hmem : ((e ⟨k, hk⟩ : {x // x ∈ W}) : ℕ) ∈ W := (e ⟨k, hk⟩).2
    have hmem' := hWsub hmem
    rw [Finset.mem_sdiff] at hmem'
    simp only [dif_pos hk]
    exact ⟨hmem'.1, hmem'.2⟩
end FactorialHypergraph
