-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.cont_uc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:07:13.336287+00:00
-- url     : https://prove2.me/submissions/33f3ccca-8365-4044-a621-3d4a5760970d

import Definitions.hex_63.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThresholdGeDimension
import Definitions.hex_d4.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousPointNormSqQuotient
import Theorems.hex_ce.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_eq_inner
import Theorems.hex_bd.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_Hf_eq_inner
import Theorems.hex_bf.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_I2_Hf_eq_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution {ι : Type} [Fintype ι] (K : Submodule ℝ (EuclideanSpace ℂ ι)) : Continuous (uc K) := by
  have hz : ∀ k, Continuous (fun v : EuclideanSpace ℂ ι => Hf v (e K k)) := fun k => by
    have : (fun v : EuclideanSpace ℂ ι => Hf v (e K k)) = fun v => ⟪e K k, v⟫_ℂ :=
      funext fun v => Hf_eq_inner v _
    rw [this]; exact continuous_const.inner continuous_id
  unfold uc z
  exact continuous_finsetSum _ fun k _ => (Complex.continuous_im.comp (hz k)).smul continuous_const
end ReciprocityTheory.ChartRestriction.G.I2.Col
