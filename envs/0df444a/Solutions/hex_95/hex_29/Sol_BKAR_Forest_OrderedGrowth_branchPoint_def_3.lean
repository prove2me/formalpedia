-- Prove2me | solution 3 for BKAR.Forest.OrderedGrowth.branchPoint_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:58.78059+00:00
-- url     : https://prove2.me/submissions/31217509-03ae-4734-b4ba-9bd9fa51013a

import Definitions.hex_d3.hex_5e.Def_BKAR_OrderedParams
import Definitions.hex_ea.hex_dd.Def_BKAR_OrderedBranch
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.OrderedGrowth
variable {F G : Forest V} {e : Edge V} {order : List (Edge V)}
theorem solution (h : OrderedGrowth F order G)
    (u : F.EdgeParam → ℝ) (ts : List ℝ) :
    h.branchPoint u ts = G.standardInterp (h.params u ts) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold h.branchPoint; try unfold G.standardInterp; try unfold h.params; first | rfl | simp_all | ring | omega | grind | aesop)
