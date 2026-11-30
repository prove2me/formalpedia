-- Prove2me | solution 1 for GlobalTheory.HormanderLimit.exists_tendstoLocallyUniformlyOn_ultrafilter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:42:07.211207+00:00
-- url     : https://prove2.me/submissions/147e2a1e-0332-44f7-a270-076af41e0ec3

import Mathlib
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_5b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EnormPowLeInvMeasureMulLintegralBall
import Definitions.hex_c9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlurisubharmonicDecreasingLimitExtension
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.L2DbarEstimates MeasureTheory Metric Set Filter
open scoped ENNReal ContDiff Topology
open GlobalTheory GlobalTheory.HormanderLimit
namespace GlobalTheory.HormanderLimit
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} {F : ℕ → E → ℂ} (hF : ∀ k, DifferentiableOn ℂ (F k) U)
    (hb : ∀ c ∈ U, ∃ r > 0, ∃ M : ℝ, ball c r ⊆ U ∧ ∀ k, ∀ z ∈ ball c r, ‖F k z‖ ≤ M)
    (𝒰 : Ultrafilter ℕ) : ∃ f : E → ℂ, TendstoLocallyUniformlyOn F f (𝒰 : Filter ℕ) U := by
  have hpt : ∀ c, ∃ a : ℂ, c ∈ U → Tendsto (fun k => F k c) (𝒰 : Filter ℕ) (𝓝 a) := by
    intro c
    by_cases hc : c ∈ U
    · obtain ⟨r, hr, M, -, hM⟩ := hb c hc
      obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) M).ultrafilter_le_nhds
        (𝒰.map fun k => F k c) (by
          rw [le_principal_iff, Ultrafilter.coe_map, mem_map]
          exact Eventually.of_forall fun k => by
            simpa using hM k c (mem_ball_self hr))
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose f hf using hpt
  refine ⟨f, Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε c hc => ?_⟩
  obtain ⟨r, hr, M, hrU, hM⟩ := hb c hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 c (mem_ball_self hr))
  set L : ℝ := (2 * M + 1) / r with hL
  have hL0 : 0 < L := by positivity
  have hlip : ∀ k, ∀ z ∈ ball c r, dist (F k z) (F k c) ≤ L * dist z c := by
    intro k z hz
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hF k).mono hrU) (fun w hw => ?_) hz
    have := norm_sub_le (F k w) (F k c)
    have h2 : dist (F k w) (F k c) < 2 * M + 1 := by
      rw [dist_eq_norm]
      linarith [hM k w hw, hM k c (mem_ball_self hr)]
    first
      | exact mem_ball.2 h2
      | exact mem_closedBall.2 h2.le
  have hlipf : ∀ z ∈ ball c r, dist (f z) (f c) ≤ L * dist z c := fun z hz =>
    le_of_tendsto ((hf z (hrU hz)).dist (hf c hc)) (Eventually.of_forall fun k => hlip k z hz)
  refine ⟨ball c (min r (ε / (3 * L))), nhdsWithin_le_nhds (ball_mem_nhds c (by positivity)), ?_⟩
  filter_upwards [(Metric.tendsto_nhds.1 (hf c hc)) (ε / 3) (by positivity)] with k hk y hy
  have hy1 : y ∈ ball c r := ball_subset_ball (min_le_left _ _) hy
  have hy2 : dist y c < ε / (3 * L) := (mem_ball.1 hy).trans_le (min_le_right _ _)
  have hy3 : L * dist y c < ε / 3 := by
    rw [lt_div_iff₀ (by positivity)] at hy2
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h1 := hlipf y hy1
  have h2 := hlip k y hy1
  have h3 := dist_triangle4 (f y) (f c) (F k c) (F k y)
  rw [dist_comm (F k y)] at h2
  rw [dist_comm] at hk
  linarith
end GlobalTheory.HormanderLimit
