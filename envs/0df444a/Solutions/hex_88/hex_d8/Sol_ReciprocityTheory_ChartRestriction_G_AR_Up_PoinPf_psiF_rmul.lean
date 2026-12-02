-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.psiF_rmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:22:47.309011+00:00
-- url     : https://prove2.me/submissions/e0e269ec-66ad-452c-823b-5e44af9e5a2e

import Definitions.hex_13.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfH
import Definitions.hex_50.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfI
import Theorems.hex_24.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_bchar_ne
import Theorems.hex_9d.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_bchar_ne
import Theorems.hex_35.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_kaY_rmul
import Theorems.hex_b1.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthogonalFrameDomain_rmul_mem_dom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
theorem _root_.solution (X : Data E r) {x0 : Frame X.Ψ r} (hx0 : IsOrth X x0) (bb : ℝ) {la : Wt X.Ψ r}
    {P : Frame X.Ψ r → ℂ} {W : Frame X.Ψ r → ℝ≥0∞} (hP : IsBEq X la P) (hW : IsMetricW X la W) :
    ∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r, psiF X x0 bb P W (rmul y b) = psiF X x0 bb P W y := by
  intro y hy b hb
  have hm : rmul y b ∈ X.dom := by
    first
      | exact OrthogonalFrameDomain.rmul_mem_dom X hy hb
      | exact ReciprocityTheory.ChartRestriction.G.FD.OrthogonalFrameDomain.rmul_mem_dom X hy hb
  unfold psiF
  rw [Set.indicator_of_mem hm, Set.indicator_of_mem hy, hP.2 y hy b hb, hW.2.1 y hy b hb,
    kaY_rmul X hx0 hy hb bb]
  congr 1
  rw [enorm_mul, mul_pow]
  have hne : ‖bchar la b‖ₑ ^ 2 ≠ 0 := pow_ne_zero _ (enorm_ne_zero.2 (bchar_ne X la hb))
  have htop : ‖bchar la b‖ₑ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top enorm_ne_top
  have hof : ENNReal.ofReal (‖bchar la b‖ ^ 2) = ‖bchar la b‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  rw [hof, ENNReal.div_eq_inv_mul]
  calc ‖bchar la b‖ₑ ^ 2 * ‖P y‖ₑ ^ 2 * ((‖bchar la b‖ₑ ^ 2)⁻¹ * W y)
      = (‖bchar la b‖ₑ ^ 2 * (‖bchar la b‖ₑ ^ 2)⁻¹) * (‖P y‖ₑ ^ 2 * W y) := by ring
    _ = ‖P y‖ₑ ^ 2 * W y := by rw [ENNReal.mul_inv_cancel hne htop, one_mul]
end ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
