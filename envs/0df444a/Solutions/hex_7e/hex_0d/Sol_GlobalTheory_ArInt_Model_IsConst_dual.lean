-- Prove2me | solution 1 for GlobalTheory.ArInt.Model.IsConst.dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:53:09.099817+00:00
-- url     : https://prove2.me/submissions/e516e3fa-51cf-40dd-8129-ec38c0cfe389

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArithBase GlobalTheory.CechPic
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ArInt.Model
variable {L M : HermLB (𝟙 (Sp ℤ))} {s t : ℝ}
namespace GlobalTheory.ArInt.Model
namespace IsConst
theorem _root_.solution (h : IsConst L s) : IsConst L.dual (-s) :=
  fun i => ⟨(h i).1, fun σ y => (congrArg (- ·) ((h i).2 σ y)).trans (by ring)⟩
end IsConst
end GlobalTheory.ArInt.Model
