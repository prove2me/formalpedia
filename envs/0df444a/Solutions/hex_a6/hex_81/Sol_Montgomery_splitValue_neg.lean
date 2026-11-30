-- Prove2me | solution 1 for Montgomery.splitValue_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:18:41.359799+00:00
-- url     : https://prove2.me/submissions/d4328a47-009c-4e9f-808e-2521c116ecbd

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Theorems.hex_4b.hex_f5.Thm_Montgomery_list_sum_map_neg

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (j : Fin r) (𝒜 : List ((Fin r → V) × ℝ)) (ℬ : List (V × V × ℝ))
    (u : V) : splitValue j (negA 𝒜) (negB ℬ) u = -splitValue j 𝒜 ℬ u := by
  have hA : (negA 𝒜).map (termA j u) = 𝒜.map fun p => -termA j u p := by
    simp only [negA, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, termA]
    split_ifs <;> simp
  have hB : (negB ℬ).map (termB u) = ℬ.map fun p => -termB u p := by
    simp only [negB, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, termB]
    ring
  rw [splitValue, splitValue, hA, hB, list_sum_map_neg, list_sum_map_neg]
  ring
end Montgomery
