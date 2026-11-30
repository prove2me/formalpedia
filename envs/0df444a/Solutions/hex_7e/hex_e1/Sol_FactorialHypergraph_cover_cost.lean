-- Prove2me | solution 1 for FactorialHypergraph.cover_cost
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:12:44.315758+00:00
-- url     : https://prove2.me/submissions/64196922-8a11-46ef-92ea-162286ebbb57

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
import Theorems.hex_cc.hex_d5.Thm_FactorialHypergraph_exists_lowweight_cover
import Theorems.hex_5f.hex_a1.Thm_FactorialHypergraph_RainbowCover_log_modulus_eq_weight
import Theorems.hex_63.hex_ae.Thm_FactorialHypergraph_kappa_le_of_cover


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (h : AnalyticInputs) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → kappa L ≤ (1 - δ) * L * Real.log L := by
  obtain ⟨δ, hδ0, hδ1, L₀, hL₀⟩ := exists_lowweight_cover h
  refine ⟨δ, hδ0, L₀, ?_⟩
  intro L hL
  obtain ⟨C, hC⟩ := hL₀ L hL
  have h1 : kappa L ≤ Real.log (C.modulus : ℝ) := kappa_le_of_cover C
  rw [C.log_modulus_eq_weight] at h1
  linarith
end FactorialHypergraph
