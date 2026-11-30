-- Prove2me | solution 1 for PaperI.split_main_cover
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:05:40.342636+00:00
-- url     : https://prove2.me/submissions/42a63d63-74b1-4939-ab92-f662eb3a3a7f

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Theorems.hex_6b.hex_d6.Thm_PaperI_fracCoverNumber_eq_fracPackingNumber
public import Theorems.hex_83.hex_1e.Thm_PaperI_split_main

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
namespace PaperI
theorem _root_.solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsSplit G) :
    (G.edgeFinset.card : ℝ) - 2 * fracCoverNumber G ≤
      (Fintype.card V : ℝ) ^ 2 / 6 + (Fintype.card V : ℝ) / 2 := by
  rw [fracCoverNumber_eq_fracPackingNumber]
  exact split_main G hG
end PaperI
