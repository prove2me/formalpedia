-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.pa_tsum_hasFDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:42:20.7873+00:00
-- url     : https://prove2.me/submissions/6b01661e-80e4-49f3-a255-493d53328887

import Definitions.hex_8f.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAB
import Definitions.hex_de.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_RCauchy
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Theorems.hex_30.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_fderiv_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex Metric
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {κ : Type} (G : κ → EuclideanSpace ℂ ι → ℂ) (hG : ∀ k, Differentiable ℂ (G k))
    (hb : ∀ R : ℝ, ∃ u : κ → ℝ, Summable u ∧ ∀ k v, ‖v‖ ≤ R → ‖G k v‖ ≤ u k)
    (x : EuclideanSpace ℂ ι) :
    Summable (fun k => fderiv ℂ (G k) x) ∧
      HasFDerivAt (fun y => ∑' k, G k y) (∑' k, fderiv ℂ (G k) x) x := by
  obtain ⟨u, hsu, hu⟩ := hb (‖x‖ + 1 + 1)
  have hbd : ∀ k y, ‖y‖ ≤ ‖x‖ + 1 → ‖fderiv ℂ (G k) y‖ ≤ Fintype.card ι * u k :=
    pa_fderiv_norm G hG (‖x‖ + 1) u hu
  have hsu' : Summable (fun k => (Fintype.card ι : ℝ) * u k) := hsu.mul_left _
  have hxs : x ∈ ball (0 : EuclideanSpace ℂ ι) (‖x‖ + 1) := by simp
  have hball : ∀ y ∈ ball (0 : EuclideanSpace ℂ ι) (‖x‖ + 1), ‖y‖ ≤ ‖x‖ + 1 := fun y hy => by
    simpa using (mem_ball_zero_iff.1 hy).le
  refine ⟨hsu'.of_norm_bounded (fun k => hbd k x (by linarith)), ?_⟩
  have hs0 : Summable (fun k => G k x) :=
    hsu.of_norm_bounded (fun k => hu k x (by linarith [norm_nonneg x]))
  exact hasFDerivAt_tsum_of_isPreconnected hsu' isOpen_ball (convex_ball _ _).isPreconnected
    (fun k y _ => (hG k y).hasFDerivAt) (fun k y hy => hbd k y (hball y hy)) hxs hs0 hxs
end ReciprocityTheory.ChartRestriction.G.I2
