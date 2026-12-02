-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.good_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:13:46.038626+00:00
-- url     : https://prove2.me/submissions/4c95da32-b23a-4d5f-a561-08d0ccba9ff6

import Definitions.hex_66.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfC
import Definitions.hex_7f.hex_89.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_MeasurableEmbeddingRotAbout
import Definitions.hex_44.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfD
import Theorems.hex_af.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_cont_nmatm
import Theorems.hex_a7.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_cont_lminor
import Theorems.hex_9c.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_nmat_zero
import Theorems.hex_f5.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_Gw_zero
import Theorems.hex_76.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_lminor_Jd
import Theorems.hex_60.hex_e0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_psgn_ne
import Theorems.hex_d4.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_nfw_zero
import Theorems.hex_2d.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_nfw_contAt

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
theorem _root_.solution (X : Data E r) (la : Wt X.Ψ r) : ∃ R > 0, ∀ w ∈ Metric.ball (0 : V (nd X)) R,
    (∀ τ, (mat (nmat X w) τ).det ≠ 0) ∧
      (∀ τ, ∀ i : Fin (r + 1), 0 < psgn X.p0 i * (lminor (Gw X w τ) i).re) ∧ 1 / 2 < nfw X la w := by
  have hdet : ∀ τ, ∀ᶠ w in 𝓝 (0 : V (nd X)), (mat (nmat X w) τ).det ≠ 0 := fun τ => by
    have hc : ContinuousAt (fun w : V (nd X) => (mat (nmat X w) τ).det) 0 :=
      (cont_nmatm X τ).matrix_det.continuousAt
    have h0 : (mat (nmat X 0) τ).det ≠ 0 := by
      rw [nmat_zero, Matrix.det_one]
      exact one_ne_zero
    exact hc.eventually_ne h0
  have hmin : ∀ τ, ∀ i : Fin (r + 1), ∀ᶠ w in 𝓝 (0 : V (nd X)),
      0 < psgn X.p0 i * (lminor (Gw X w τ) i).re := fun τ i => by
    have hc : ContinuousAt (fun w => psgn X.p0 i * (lminor (Gw X w τ) i).re) 0 :=
      (continuous_const.mul (Complex.continuous_re.comp (cont_lminor X τ i))).continuousAt
    have h0 : 0 < psgn X.p0 i * (lminor (Gw X 0 τ) i).re := by
      rw [Gw_zero, lminor_Jd, Complex.ofReal_re]
      exact mul_self_pos.2 (psgn_ne _ _)
    exact hc.eventually (lt_mem_nhds h0)
  have hnf : ∀ᶠ w in 𝓝 (0 : V (nd X)), 1 / 2 < nfw X la w :=
    (nfw_contAt X la).eventually (lt_mem_nhds (by rw [nfw_zero]; norm_num))
  have hall : ∀ᶠ w in 𝓝 (0 : V (nd X)), (∀ τ, (mat (nmat X w) τ).det ≠ 0) ∧
      (∀ τ, ∀ i : Fin (r + 1), 0 < psgn X.p0 i * (lminor (Gw X w τ) i).re) ∧ 1 / 2 < nfw X la w :=
    (Filter.eventually_all.2 hdet).and
      ((Filter.eventually_all.2 fun τ => Filter.eventually_all.2 (hmin τ)).and hnf)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
  exact ⟨R, hR, hball⟩
end ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
