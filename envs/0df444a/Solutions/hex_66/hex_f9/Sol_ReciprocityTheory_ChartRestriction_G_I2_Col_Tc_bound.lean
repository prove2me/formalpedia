-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.Tc_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:06:49.814428+00:00
-- url     : https://prove2.me/submissions/9ec16fe5-52d9-419a-a4af-ae4d00f00d54

import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_f6.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DifferentiableZeroModeLiftOf
import Theorems.hex_4f.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_exp_shift_le
import Theorems.hex_ce.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_norm_Tc_le
import Theorems.hex_f2.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_norm_uc_le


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
  {β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ} (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound)
  {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ t, ‖β t‖ ^ 2 * Real.exp (-(P.q * Real.pi) * ‖t‖ ^ 2) ≤ B ^ 2)
include hI hP hA hB0 hB
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (R : ℝ) (c : Qc X I) (v : Vsp X.dim) (hv : ‖v‖ ≤ R) :
    ‖Tc X I P.q β c v‖ ≤ B * Real.exp (P.q * Real.pi * R ^ 2 / 2) *
      (Real.exp (P.q * Real.pi * R ^ 2) * Real.exp (-(Real.pi / 2 * P.q) * ‖uQ X I c‖ ^ 2)) := by
  have hq : (0 : ℝ) ≤ P.q * Real.pi := by positivity
  have hv2 : ‖v‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
  have hu2 : ‖uc (IR I) v‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_uc_le hI.iso v).trans hv) 2
  refine (norm_Tc_le hI hB0 hB c v).trans ?_
  rw [mul_assoc, mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hB0
  apply mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) _ (by positivity) (by positivity)
  refine (exp_shift_le hI (P.q * Real.pi) hq _ _).trans ?_
  apply mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) (le_of_eq ?_) (by positivity) (by positivity)
  congr 1; ring
end ReciprocityTheory.ChartRestriction.G.I2.Col
