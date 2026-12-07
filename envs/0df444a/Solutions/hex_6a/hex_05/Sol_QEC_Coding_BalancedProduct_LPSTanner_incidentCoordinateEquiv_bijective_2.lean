-- Prove2me | solution 2 for QEC.Coding.BalancedProduct.LPSTanner.incidentCoordinateEquiv_bijective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:45:55.947135+00:00
-- url     : https://prove2.me/submissions/d42ee3c8-eedd-4e0a-b22c-4095364e88ba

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
