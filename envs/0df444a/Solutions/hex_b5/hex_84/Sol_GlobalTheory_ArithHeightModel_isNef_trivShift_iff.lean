-- Prove2me | solution 1 for GlobalTheory.ArithHeightModel.isNef_trivShift_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:50:11.824138+00:00
-- url     : https://prove2.me/submissions/3d59dd41-654f-45aa-805a-f5b4dcefcf3c

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_aa.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolumeBallOne
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Theorems.hex_66.hex_e3.Thm_GlobalTheory_HermLB_isNef_triv
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_5b.hex_84.Thm_GlobalTheory_isNef_iff
import Theorems.hex_55.hex_0c.Thm_GlobalTheory_isNef_triv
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V cHess leviV wd wdb bas)
open GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open scoped ContDiff ENNReal
open GlobalTheory GlobalTheory.ArithHeightModel
variable {k : Type} [CommRing k] {σ : k →+* ℂ} {D : ℕ}
namespace GlobalTheory.ArithHeightModel
theorem _root_.solution (t : ℝ) : (ArithBase.trivShift t).IsNef 0 ↔ 0 ≤ t := by
  rw [(ArithBase.isArithHeight_trivShift t).isNef_iff ArithBase.isArithVar_int]
  refine ⟨fun h => ?_, fun ht => ⟨(HermLB.isNef_triv _ 0).semiPos.shift _ _, fun Z i _ _ _ => ?_⟩⟩
  · refine (h.2 _ (𝟙 _) ArithBase.isArithVar_int.dim_eq).trans_eq (if_pos (Ideal.ext fun n => ?_))
    exact (ArithBase.mem_asIdeal_iff (𝟙 (Sp ℤ)) n).trans
      (have := ArithBase.isArithVar_int.charZero; Int.cast_eq_zero)
  · split_ifs
    · exact ht
    · exact Real.log_natCast_nonneg _
end GlobalTheory.ArithHeightModel
