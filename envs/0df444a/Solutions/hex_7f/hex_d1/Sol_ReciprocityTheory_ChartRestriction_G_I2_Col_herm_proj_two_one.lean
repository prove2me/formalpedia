-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.herm_proj_two_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:55:38.010941+00:00
-- url     : https://prove2.me/submissions/158aa6fa-e929-45ec-8d72-cdb359d329b8

import Definitions.hex_e6.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitA
import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Theorems.hex_6d.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_smul_r
import Theorems.hex_04.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_sum_r
import Theorems.hex_e1.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_coord_proj_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {ι : Type} [Fintype ι]
variable (K : Submodule ℝ (EuclideanSpace ℂ ι))
variable {K}
variable (hK : ∀ a ∈ K, ∀ b ∈ K, (Hf a b).im = 0)
include hK
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (v w : EuclideanSpace ℂ ι) : Hf (p2 K v) (p1 K w) = 0 := by
  rw [p1, Hf_sum_r]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Hf_smul_r]
  have h := coord_proj_two hK k v
  unfold z at h
  rw [h, mul_zero]
end ReciprocityTheory.ChartRestriction.G.I2.Col
