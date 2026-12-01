-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.k4count_cutB_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:28:22.271755+00:00
-- url     : https://prove2.me/submissions/52ec374d-40f8-4148-9fb4-ec865aebb6ca

module
public import Definitions.hex_d6.hex_fa.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutCapacity
public import Mathlib.Tactic.Linarith
public import Definitions.hex_74.hex_4e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutPartnerCount
public import Theorems.hex_11.hex_20.Thm_LeanPool_DrossFractionalTriangleDecomposition_k4count_cut_partition

set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) (wΔ : ℝ)
    (C : Contrib.MaxFlowMinCut.Cut (drossNet G wΔ)) :
    (numK4Through G u v : ℝ) - ((cutA G wΔ C).card : ℝ) ≤
      (((cutB G wΔ C).filter (fun e' => K4pair G (s(u, v)) e')).card : ℝ) := by
  have hAle : ((cutA G wΔ C).filter (fun e' =>
      K4pair G (s(u, v)) e')).card ≤ (cutA G wΔ C).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hcard := k4count_cut_partition G huv wΔ C
  have hAle' : (((cutA G wΔ C).filter (fun e' =>
      K4pair G (s(u, v)) e')).card : ℝ) ≤ ((cutA G wΔ C).card : ℝ) := by
    exact_mod_cast hAle
  have hcard' : (numK4Through G u v : ℝ) =
      (((cutA G wΔ C).filter (fun e' => K4pair G (s(u, v)) e')).card : ℝ) +
      (((cutB G wΔ C).filter (fun e' => K4pair G (s(u, v)) e')).card : ℝ) := by
    exact_mod_cast hcard
  linarith
end LeanPool.DrossFractionalTriangleDecomposition
