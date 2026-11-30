-- Prove2me | solution 1 for FactorialHypergraph.main_quantitative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:28:48.168136+00:00
-- url     : https://prove2.me/submissions/2b1d9f2d-83c7-4cee-80fa-f0cef2dc6e64

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
import Theorems.hex_cc.hex_d5.Thm_FactorialHypergraph_exists_lowweight_cover
import Theorems.hex_77.hex_e1.Thm_FactorialHypergraph_modulus_le_of_weight
import Theorems.hex_24.hex_69.Thm_FactorialHypergraph_transference


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (h : AnalyticInputs) :
    ∃ η : ℝ, 0 < η ∧ ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L →
      ((L + 1).factorial : ℝ) ^ η / (100 * Real.log L) ≤ ((goodSet L).card : ℝ) := by
  obtain ⟨δ, hδ0, hδ1, L₀, hL₀⟩ := exists_lowweight_cover h
  obtain ⟨L₁, hL₁⟩ := transference (δ / 2) (by positivity) (by linarith)
  refine ⟨δ / 4, by positivity, max (max L₀ L₁) (max 1 ⌈Real.exp (4 / δ)⌉₊), ?_⟩
  intro L hL
  have hL₀' : L₀ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL₁' : L₁ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLone : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLceil : ⌈Real.exp (4 / δ)⌉₊ ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hexp : Real.exp (4 / δ) ≤ (L : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hLceil)
  have hlog : 4 / δ ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at this
  obtain ⟨C, hC⟩ := hL₀ L hL₀'
  have hmod := modulus_le_of_weight C hδ0 hδ1 hLone hlog hC
  have hfin := hL₁ L hL₁' C hmod
  have hexpeq : δ / 2 / 2 = δ / 4 := by ring
  rwa [hexpeq] at hfin
end FactorialHypergraph
