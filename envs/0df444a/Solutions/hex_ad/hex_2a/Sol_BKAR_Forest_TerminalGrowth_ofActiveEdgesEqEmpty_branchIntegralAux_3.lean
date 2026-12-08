-- Prove2me | solution 3 for BKAR.Forest.TerminalGrowth.ofActiveEdgesEqEmpty_branchIntegralAux
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:53:19.773474+00:00
-- url     : https://prove2.me/submissions/ca3918b7-08bf-480e-a936-c24d5eb02547

import Definitions.hex_2d.hex_7f.Def_BKAR_OrderedRemainder
import Definitions.hex_6b.hex_2c.Def_BKAR_OrderedTerminalGrowth
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.TerminalGrowth
variable {F : Forest V}
theorem solution
    (F : Forest V) (hF : F.activeEdges = ∅)
    (top : ℝ) (u : F.EdgeParam → ℝ) (ρ : (Edge V → ℝ) → ℝ) :
    (ofActiveEdgesEqEmpty F hF).branchIntegralAux top u ρ =
      ρ (F.standardInterp u) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ofActiveEdgesEqEmpty; try unfold branchIntegralAux; try unfold top; first | rfl | ring | abel | norm_num | simp_all | grind)
