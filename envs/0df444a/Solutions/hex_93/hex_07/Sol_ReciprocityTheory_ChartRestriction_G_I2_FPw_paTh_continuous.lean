-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.FPw.paTh_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:38:37.164098+00:00
-- url     : https://prove2.me/submissions/f20ac725-8cd1-4a2b-b255-d8555bb8a148

import Definitions.hex_a3.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_DetMEq
import Definitions.hex_ec.hex_d1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_PaThContinuous
import Theorems.hex_19.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_lat_summable
import Theorems.hex_81.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paU_continuous
import Theorems.hex_1d.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paU_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.I2.FPw
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2.FPw
theorem _root_.solution (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound) (Y : GT ι) {q c : ℕ} {R0 : ℝ}
    (hq : 1 ≤ q) (hR0 : 0 < R0)
    (hlat : ∀ γ ∈ lat Y.b, γ ≠ 0 → R0 ≤ Real.sqrt (q * Real.pi) * ‖γ‖)
    (hR : 16 * (2 * (Fintype.card ι : ℝ) + 1) ≤ R0 ^ 2)
    {F : EuclideanSpace ℂ ι → ℂ} (hF : F ∈ paPoly c) : Continuous (paTh Y q F) := by
  obtain ⟨C, hC0, hb⟩ := paU_pt (q := q) hF
  have hL := lat_summable (c := c) hP hA Y hq hR0 hlat hR
  rw [continuous_iff_continuousAt]
  intro v0
  set R := ‖v0‖ + 1 with hRdef
  have hon : ContinuousOn (fun v => ∑' γ : lat Y.b, Y.ka γ * paU q γ F v) (Metric.ball v0 1) := by
    refine continuousOn_tsum (u := fun γ : lat Y.b => C * (1 + R) ^ c * Real.exp ((q * Real.pi) * R ^ 2) *
      ((1 + ‖(γ : EuclideanSpace ℂ ι)‖) ^ (2 * c) *
        Real.exp (-(q * Real.pi) * ‖(γ : EuclideanSpace ℂ ι)‖ ^ 2 / 4)))
      (fun γ => (continuous_const.mul (paU_continuous (q := q) _ hF)).continuousOn)
      (hL.mul_left _) (fun γ v hv => ?_)
    rw [norm_mul, Y.ka_abs γ γ.2, one_mul]
    refine (hb γ v).trans ?_
    have hvR : ‖v‖ ≤ R := by
      have h1 := Metric.mem_ball.1 hv
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le v v0
      linarith
    have hv0 := norm_nonneg v
    have hq0 : 0 ≤ (q : ℝ) * Real.pi := by positivity
    have hsq : (q * Real.pi) * ‖v‖ ^ 2 ≤ (q * Real.pi) * R ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hvR 2) hq0
    gcongr
  exact hon.continuousAt (Metric.ball_mem_nhds v0 one_pos)
end ReciprocityTheory.ChartRestriction.G.I2.FPw
