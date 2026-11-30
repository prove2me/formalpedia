-- Prove2me | solution 1 for GlobalTheory.genDirichlet_eqOn_ball_inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:16:38.913653+00:00
-- url     : https://prove2.me/submissions/ef4f1b69-b4cf-49aa-9945-3bc15b8df210

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandauSummableOfExpDirichletSeriesEntire
import Definitions.hex_dd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenDirichletHasSumIteratedDeriv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Classical Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {F Φ : ℂ → ℂ} {T r s : ℝ} (hr : 0 < r) (hsT : s ≤ T)
    (hF : DifferentiableOn ℂ F (Metric.ball (T : ℂ) r))
    (hΦ : DifferentiableOn ℂ Φ {z : ℂ | s < z.re})
    (heq : ∀ y : ℝ, T < y → y < T + r → F y = Φ y) :
    ∀ z ∈ Metric.ball (T : ℂ) r ∩ {z : ℂ | s < z.re}, F z = Φ z := by
  have hU : IsOpen (Metric.ball (T : ℂ) r ∩ {z : ℂ | s < z.re}) :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hconv : Convex ℝ (Metric.ball (T : ℂ) r ∩ {z : ℂ | s < z.re}) :=
    (convex_ball _ _).inter (convex_halfSpace_re_gt s)
  have hFa : AnalyticOnNhd ℂ F (Metric.ball (T : ℂ) r ∩ {z : ℂ | s < z.re}) :=
    (hF.mono Set.inter_subset_left).analyticOnNhd hU
  have hΦa : AnalyticOnNhd ℂ Φ (Metric.ball (T : ℂ) r ∩ {z : ℂ | s < z.re}) :=
    (hΦ.mono Set.inter_subset_right).analyticOnNhd hU
  have hc : ((T + r / 2 : ℝ) : ℂ) ∈ Metric.ball (T : ℂ) r ∩ {z : ℂ | s < z.re} := by
    constructor
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    · show s < ((T + r / 2 : ℝ) : ℂ).re
      rw [Complex.ofReal_re]; linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] ((T + r / 2 : ℝ) : ℂ), F z = Φ z := by
    have ht : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[>] (T + r / 2)) (𝓝[≠] ((T + r / 2 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_inj]
        exact ne_of_gt hy
    refine ht.frequently (Eventually.frequently ?_)
    have : Set.Ioo (T + r / 2) (T + r) ∈ 𝓝[>] (T + r / 2) := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [this] with y hy
    exact heq y (by linarith [hy.1]) hy.2
  exact hFa.eqOn_of_preconnected_of_frequently_eq hΦa hconv.isPreconnected hc hfreq
end GlobalTheory
