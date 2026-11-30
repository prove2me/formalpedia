-- Prove2me | solution 1 for ErdosPaperI.paperI_main
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:04:10.501411+00:00
-- url     : https://prove2.me/submissions/28a1f222-ce58-41e9-9e0d-70c813b064fc

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
public import Theorems.hex_e5.hex_a0.Thm_ErdosPaperI_Split_toLib_n
public import Theorems.hex_06.hex_81.Thm_ErdosPaperI_Split_toLib_Phi
public import Theorems.hex_ac.hex_0e.Thm_PaperI_paperI_main


set_option autoImplicit true
@[expose] public section
public section
open ErdosPaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
namespace ErdosPaperI
theorem _root_.solution (G : Split) : G.Phi ≤ (G.n : ℝ) ^ 2 / 6 + (G.n : ℝ) := by
  rw [← G.toLib_Phi, ← G.toLib_n]
  exact PaperI.paperI_main G.toLib
end ErdosPaperI
