-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.coord_proj_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:38:14.704537+00:00
-- url     : https://prove2.me/submissions/6779a342-d144-4e23-8005-ab750c457bdd

import Definitions.hex_e6.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitA
import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Theorems.hex_ab.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_smul_l
import Theorems.hex_c2.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_sum_l
import Theorems.hex_06.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_e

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
theorem _root_.solution (l : Fin (dK K)) (v : EuclideanSpace ℂ ι) : z K l (p1 K v) = z K l v := by
  simp only [z, p1, Hf_sum_l, Hf_smul_l, Hf_e hK, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
end ReciprocityTheory.ChartRestriction.G.I2.Col
