-- Prove2me | solution 1 for GlobalTheory.Adelic.projTuple.exists_isHeight_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:02:11.838728+00:00
-- url     : https://prove2.me/submissions/19f66e56-d4de-4d29-847b-2f9f8d3dbfcc

import Mathlib
import Definitions.hex_69.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointHeight
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockSphereMeanLinForm
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Theorems.hex_09.hex_89.Thm_GlobalTheory_Adelic_projSys_imageIdeal_eq_bot
import Theorems.hex_b8.hex_85.Thm_GlobalTheory_ChowHt_Model_isChowForm_line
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
theorem _root_.solution : ∃ h, (projTuple 1).IsHeight h :=
  ⟨_ / 2, 1, _, one_pos, (projSys.imageIdeal_eq_bot ℚ 1).symm ▸ Model.isChowForm_line ℚ, by
    rw [Nat.cast_one, mul_one, one_add_one_eq_two, mul_div_cancel₀ _ two_ne_zero]⟩
end GlobalTheory.Adelic.projTuple
