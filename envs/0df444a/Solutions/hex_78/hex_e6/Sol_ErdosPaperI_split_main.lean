-- Prove2me | solution 1 for ErdosPaperI.split_main
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:11:46.370934+00:00
-- url     : https://prove2.me/submissions/2d3484d0-f26c-4113-94cc-db4b18a266df

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
public import Theorems.hex_eb.hex_57.Thm_ErdosPaperI_IsSplit_toLib
public import Theorems.hex_c5.hex_0e.Thm_ErdosPaperI_fracPackingNumber_eq_lib
public import Theorems.hex_83.hex_1e.Thm_PaperI_split_main


set_option autoImplicit true
@[expose] public section
public section
open ErdosPaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
namespace ErdosPaperI
theorem _root_.solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsSplit G) :
    (G.edgeFinset.card : ℝ) - 2 * fracPackingNumber G ≤
      (Fintype.card V : ℝ) ^ 2 / 6 + (Fintype.card V : ℝ) / 2 := by
  rw [fracPackingNumber_eq_lib]
  exact PaperI.split_main G hG.toLib
end ErdosPaperI
