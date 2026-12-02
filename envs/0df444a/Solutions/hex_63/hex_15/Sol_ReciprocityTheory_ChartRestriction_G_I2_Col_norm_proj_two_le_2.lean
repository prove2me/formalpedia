-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.Col.norm_proj_two_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:24:06.847595+00:00
-- url     : https://prove2.me/submissions/3820e69b-6ea2-44eb-af8f-6aa68b3a9dd4

import Definitions.hex_e6.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitA
import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Theorems.hex_30.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_norm_sq_decomp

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
theorem _root_.solution (v : EuclideanSpace ℂ ι) : ‖p2 K v‖ ≤ ‖v‖ := by
  have h := norm_sq_decomp hK v
  have h0 : 0 ≤ ∑ k, ‖z K k v‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  nlinarith [norm_nonneg (p2 K v), norm_nonneg v]
end ReciprocityTheory.ChartRestriction.G.I2.Col
