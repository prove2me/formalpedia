-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.exp_shift_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:37:26.356029+00:00
-- url     : https://prove2.me/submissions/ce0b55ff-1c51-486e-958c-19b363212988

import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_f6.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DifferentiableZeroModeLiftOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (q : ℕ) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
include hI
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (a : ℝ) (ha : 0 ≤ a) (u w : Vsp X.dim) :
    Real.exp (-a * ‖u - w‖ ^ 2) ≤ Real.exp (a * ‖u‖ ^ 2) * Real.exp (-(a / 2) * ‖w‖ ^ 2) := by
  have h1 : ‖w‖ ≤ ‖u‖ + ‖u - w‖ := by
    calc ‖w‖ = ‖u - (u - w)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖u‖ + ‖u - w‖ := norm_sub_le _ _
  have h2 : ‖w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖u - w‖ ^ 2 := by
    nlinarith [norm_nonneg w, norm_nonneg u, norm_nonneg (u - w), sq_nonneg (‖u‖ - ‖u - w‖)]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith [mul_le_mul_of_nonneg_left h2 ha]
end ReciprocityTheory.ChartRestriction.G.I2.Col
