-- Prove2me | solution 3 for QEC.Coding.BalancedProduct.LPSTanner.incidentCoordinateEquiv_bijective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:07:23.147705+00:00
-- url     : https://prove2.me/submissions/b75255fb-5f24-444e-8706-639fcec0dfcc

import Definitions.hex_47.hex_fe.Def_QEC_Coding_BalancedProduct_GVPlus
import Definitions.hex_cb.hex_84.Def_QEC_Coding_BalancedProduct_LPSGraph
import Definitions.hex_48.hex_79.Def_QEC_Coding_BalancedProduct_TannerExpansion
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Units
import Definitions.hex_7e.hex_fa.Def_QEC_Coding_BalancedProduct_LPSTanner
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.LPSTanner
open Classical
open GVPlus LPSGenerators LPSGraph
theorem solution
    (q : ℕ) [Fact q.Prime]
    (hq40 : 40 < q)
    (hq : legendreSym q 401 = -1)
    (g : PGL(2, ZMod q)) :
    Function.Bijective (incidentCoordinateEquiv q hq40 hq g) := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold Function.Bijective; try unfold incidentCoordinateEquiv; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
