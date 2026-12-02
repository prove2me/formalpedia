-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.diff_sP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:08:24.517808+00:00
-- url     : https://prove2.me/submissions/0260ce5f-6bf7-4fbf-8cb0-cf47850712a6

import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_f6.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DifferentiableZeroModeLiftOf
import Theorems.hex_a8.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_summable_gauss
import Theorems.hex_d4.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_diff_Tm
import Theorems.hex_66.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Tc_bound
import Theorems.hex_59.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_tsum_hasFDeriv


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
theorem _root_.solution (hβd : Differentiable ℂ β) : Differentiable ℂ (sP X I P.q β) := by
  intro x
  have hb : ∀ R : ℝ, ∃ u : Qc X I → ℝ, Summable u ∧
      ∀ c v, ‖v‖ ≤ R → ‖Tc X I P.q β c v‖ ≤ u c := by
    intro R
    exact ⟨_, ((summable_gauss hI hP hA (Real.pi / 2) (by linarith [Real.pi_gt_three])).mul_left
      (Real.exp (P.q * Real.pi * R ^ 2))).mul_left (B * Real.exp (P.q * Real.pi * R ^ 2 / 2)),
      fun c v hv => Tc_bound hI hP hA hB0 hB R c v hv⟩
  exact (pa_tsum_hasFDeriv (fun c => Tc X I P.q β c)
    (fun c => diff_Tm (q := P.q) hβd _) hb x).2.differentiableAt
end ReciprocityTheory.ChartRestriction.G.I2.Col
