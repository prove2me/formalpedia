-- Prove2me | solution 1 for GlobalTheory.ne_zero_on_hyperplane_of_eventually_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:25:52.556988+00:00
-- url     : https://prove2.me/submissions/bc13ef75-2b8a-4189-a65d-32094817c114

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
import Theorems.hex_03.hex_00.Thm_GlobalTheory_update_mem_polydisc
import Theorems.hex_a7.hex_ce.Thm_GlobalTheory_differentiableOn_comp_update_polydisc
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_HasLogGrowth_comp
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_IsLogBoundedScalar_comp
import Theorems.hex_03.hex_84.Thm_GlobalTheory_IsLogBoundedScalar_mono
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_IsLogBounded_comp
import Theorems.hex_95.hex_d9.Thm_GlobalTheory_IsLogBounded_mono
import Theorems.hex_96.hex_93.Thm_GlobalTheory_SCV_eqOn_of_eventuallyEq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open Filter Metric Function
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ}
namespace GlobalTheory
theorem _root_.solution {g : (ι → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g (univ.pi fun j => ball 0 (r j))) (i : ι)
    (h1 : ∃ z ∈ univ.pi fun j => ball (0 : ℂ) (r j), g (update z i 0) ≠ 0) {a : ι → ℂ}
    (ha : a ∈ univ.pi fun j => ball (0 : ℂ) (r j))
    (h0 : ∀ᶠ z in 𝓝 a, ∀ t ∈ ball (0 : ℂ) (r i), t ≠ 0 → g (update z i t) ≠ 0) :
    g (update a i 0) ≠ 0 := by
  have hU : IsOpen (univ.pi fun j => ball (0 : ℂ) (r j)) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_ball
  have hr : 0 < r i := pos_of_mem_ball (ha i trivial)
  have hp : DifferentiableOn ℂ (fun z => g (update z i 0)) (univ.pi fun j => ball 0 (r j)) := by
    refine hg.comp (Differentiable.differentiableOn (differentiable_pi.2 fun j => ?_))
      fun z hz => update_mem_polydisc hz (mem_ball_self hr)
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simpa [hj] using differentiable_apply j
  have hfr : ∃ᶠ z in 𝓝 a, g (update z i 0) ≠ 0 := by
    intro hev
    obtain ⟨z, hz, hz'⟩ := h1
    exact hz' (SCV.eqOn_of_eventuallyEq hU
      (convex_pi fun j _ => convex_ball (0 : ℂ) (r j)).isPreconnected hp
      (differentiableOn_const 0) ha (hev.mono fun z hz => not_not.1 hz) hz)
  have hsub : closedBall (0 : ℂ) (r i / 2) ⊆ ball 0 (r i) := closedBall_subset_ball (by linarith)
  have hsub' : sphere (0 : ℂ) (r i / 2) ⊆ ball 0 (r i) := sphere_subset_closedBall.trans hsub
  have hne : ∀ t ∈ sphere (0 : ℂ) (r i / 2), t ≠ 0 := fun t ht => ne_of_mem_sphere ht (by linarith)
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_sphere (0 : ℂ) (r i / 2)).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 (by linarith))
    ((differentiableOn_comp_update_polydisc hg i ha).continuousOn.mono hsub').norm
  have hc : 0 < ‖g (update a i t₀)‖ :=
    norm_pos_iff.2 (h0.self_of_nhds t₀ (hsub' ht₀) (hne t₀ ht₀))
  set c := ‖g (update a i t₀)‖ / 2 with hcdef
  have hc0 : 0 < c := by positivity
  have h2 : ∀ᶠ z in 𝓝 a, ∀ t ∈ sphere (0 : ℂ) (r i / 2), c < ‖g (update z i t)‖ := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun t ht => ?_
    have h3 : ContinuousAt (fun p : (ι → ℂ) × ℂ => ‖g (update p.1 i p.2)‖) (a, t) := by
      refine ContinuousAt.norm (ContinuousAt.comp (g := g) ?_
        (continuous_fst.update i continuous_snd).continuousAt)
      exact (hg.differentiableAt (hU.mem_nhds (update_mem_polydisc ha (hsub' ht)))).continuousAt
    refine h3.eventually (lt_mem_nhds ?_)
    exact (half_lt_self hc).trans_le (hmin ht)
  have h4 : ∃ᶠ z in 𝓝 a, c ≤ ‖g (update z i 0)‖ := by
    refine (hfr.and_eventually (h0.and (h2.and (hU.mem_nhds ha)))).mono ?_
    rintro z ⟨hz1, hz2, hz3, hz4⟩
    have h5 : DifferentiableOn ℂ (fun t => (g (update z i t))⁻¹) (ball 0 (r i)) := by
      refine (differentiableOn_comp_update_polydisc hg i hz4).inv fun t ht => ?_
      rcases eq_or_ne t 0 with rfl | ht0
      exacts [hz1, hz2 t ht ht0]
    have h6 : ‖(g (update z i 0))⁻¹‖ ≤ c⁻¹ := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        (h5.diffContOnCl_ball hsub) (fun t ht => ?_) (subset_closure (mem_ball_self (by linarith)))
      rw [frontier_ball _ (by linarith)] at ht
      rw [norm_inv]
      exact inv_anti₀ hc0 (hz3 t ht).le
    rwa [norm_inv, inv_le_inv₀ (norm_pos_iff.2 hz1) hc0] at h6
  have h7 : c ≤ ‖g (update a i 0)‖ := ge_of_tendsto_of_frequently
    (hp.differentiableAt (hU.mem_nhds ha)).continuousAt.norm h4
  exact norm_pos_iff.1 (hc0.trans_le h7)
end GlobalTheory
