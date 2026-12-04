-- Prove2me | solution 1 for GlobalTheory.Adelic.projTuple.isMetrized
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:02:15.630969+00:00
-- url     : https://prove2.me/submissions/b3f068c9-b7e4-4f1f-b7f5-b0e382e10df5

import Mathlib
import Definitions.hex_69.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointHeight
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockSphereMeanLinForm
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Theorems.hex_c3.hex_ad.Thm_GlobalTheory_Adelic_Tuple_IsAdelic_isMetrized
import Theorems.hex_85.hex_f6.Thm_GlobalTheory_Adelic_projTuple_isAdelic
import Theorems.hex_cc.hex_f6.Thm_GlobalTheory_Adelic_projSys_del_eq_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt
open GlobalTheory.Adelic.projTuple
variable (M : ℕ)
namespace GlobalTheory.Adelic.projTuple
theorem _root_.solution (hM : 1 ≤ M) : (projTuple M).IsMetrized :=
  (isAdelic M hM).isMetrized ((projSys.del_eq_one ℚ M).symm ▸ one_pos)
end GlobalTheory.Adelic.projTuple
