-- Prove2me | solution 1 for FactorialHypergraph.largePrimeFactor_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:24:42.448567+00:00
-- url     : https://prove2.me/submissions/e32edc36-aff1-4168-a8d4-4376cf3dfbae

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Theorems.hex_1a.hex_e0.Thm_FactorialHypergraph_largePrimeFactor_of_inputs_eight
import Theorems.hex_74.hex_2f.Thm_FactorialHypergraph_largePrimeFactorSet8_subset


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (h : LargePrimeInputs) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSet N).card : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := largePrimeFactor_of_inputs_eight h
  refine ⟨N₀, fun N hN => le_trans (hN₀ N hN) ?_⟩
  exact_mod_cast Nat.cast_le.mpr (Finset.card_le_card (largePrimeFactorSet8_subset N))
end FactorialHypergraph
