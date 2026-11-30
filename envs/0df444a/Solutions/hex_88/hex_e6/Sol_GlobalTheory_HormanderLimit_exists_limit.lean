-- Prove2me | solution 1 for GlobalTheory.HormanderLimit.exists_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:02:42.581939+00:00
-- url     : https://prove2.me/submissions/95e1daa7-9d1a-4b28-928b-4f276b2be15a

import Mathlib
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_5b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EnormPowLeInvMeasureMulLintegralBall
import Definitions.hex_c9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlurisubharmonicDecreasingLimitExtension
import Theorems.hex_6e.hex_2b.Thm_GlobalTheory_HormanderLimit_exists_tendstoLocallyUniformlyOn_ultrafilter
import Theorems.hex_6a.hex_ea.Thm_GlobalTheory_HormanderLimit_locally_bounded_of_lintegral
import Theorems.hex_ab.hex_0b.Thm_GlobalTheory_SCV_differentiableOn_of_tendstoLocallyUniformlyOn
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub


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
theorem _root_.solution {n : ℕ} {U : Set (V n)} (hU : IsOpen U) (K : ℕ → Set (V n))
    (hKc : ∀ j, IsCompact (K j)) (hKU : ∀ j, K j ⊆ U) (hK : ∀ y ∈ U, ∀ᶠ j in atTop, y ∈ K j)
    {φ : ℕ → V n → ℝ} (hφ : ∀ k, ContinuousOn (φ k) U) (hdec : ∀ k, ∀ y ∈ U, φ (k + 1) y ≤ φ k y)
    {F0 : V n → ℂ} (hF0 : ContinuousOn F0 U) {A : ℝ≥0∞} (hA : A ≠ ⊤) {F : ℕ → V n → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F k) U)
    (hest : ∀ k, ∫⁻ y in U, ENNReal.ofReal (‖F0 y - F k y‖ ^ 2 * Real.exp (-φ k y)) ≤ A) :
    ∃ f : V n → ℂ, DifferentiableOn ℂ f U ∧
      ∫⁻ y in U, ENNReal.ofReal (‖F0 y - f y‖ ^ 2) * ⨆ k, ENNReal.ofReal (Real.exp (-φ k y)) ≤ A := by
  have hanti : ∀ y ∈ U, Antitone fun k => φ k y := fun y hy =>
    antitone_nat_of_succ_le fun k => hdec k y hy
  have hloc : ∀ S ⊆ U, IsCompact S → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, ∫⁻ z in S, ‖F k z‖ₑ ^ 2 ≤ C := by
    intro S hSU hS
    obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn ((hφ 0).mono hSU)
    obtain ⟨N, hN⟩ := hS.exists_bound_of_continuousOn (hF0.mono hSU)
    refine ⟨ENNReal.ofReal (2 * N ^ 2) * volume S + ENNReal.ofReal (2 * Real.exp M) * A,
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS.measure_lt_top.ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA⟩, fun k => ?_⟩
    calc ∫⁻ z in S, ‖F k z‖ₑ ^ 2
        ≤ ∫⁻ z in S, (ENNReal.ofReal (2 * N ^ 2) + ENNReal.ofReal (2 * Real.exp M) *
            ENNReal.ofReal (‖F0 z - F k z‖ ^ 2 * Real.exp (-φ k z))) := by
          refine setLIntegral_mono' hS.measurableSet fun z hz => ?_
          rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : φ k z ≤ M :=
            (hanti z (hSU hz) (Nat.zero_le k)).trans ((le_abs_self _).trans (hM z hz))
          have h2 : 1 ≤ Real.exp M * Real.exp (-φ k z) := by
            rw [← Real.exp_add]
            exact Real.one_le_exp (by linarith)
          have h3 : ‖F k z‖ ≤ N + ‖F0 z - F k z‖ := by
            have := norm_sub_le (F0 z) (F0 z - F k z)
            rw [sub_sub_cancel] at this
            linarith [hN z hz]
          have h4 : ‖F k z‖ ^ 2 ≤ (N + ‖F0 z - F k z‖) ^ 2 := by gcongr
          have h5 : ‖F0 z - F k z‖ ^ 2 * 1 ≤
              ‖F0 z - F k z‖ ^ 2 * (Real.exp M * Real.exp (-φ k z)) := by gcongr
          nlinarith [sq_nonneg (N - ‖F0 z - F k z‖)]
      _ ≤ _ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact (lintegral_mono_set hSU).trans (hest k)
  obtain ⟨f, hf⟩ := exists_tendstoLocallyUniformlyOn_ultrafilter hF
    (locally_bounded_of_lintegral hU hF hloc) (hyperfilter ℕ)
  have hfd : DifferentiableOn ℂ f U :=
    GlobalTheory.SCV.differentiableOn_of_tendstoLocallyUniformlyOn hU hf (Eventually.of_forall hF)
  have hsel : ∀ j : ℕ, ∃ k, j ≤ k ∧ ∀ y ∈ K j, dist (f y) (F k y) < 1 / ((j : ℝ) + 1) := by
    intro j
    have h1 := Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hf (K j) (hKU j) (hKc j))
      (1 / ((j : ℝ) + 1)) (by positivity)
    have h2 : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), j ≤ k :=
      Nat.hyperfilter_le_atTop (eventually_ge_atTop j)
    exact (h2.and h1).exists
  choose σ hσ hσK using hsel
  have hlim : ∀ y ∈ U, Tendsto (fun j => F (σ j) y) atTop (𝓝 (f y)) := by
    intro y hy
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hK y hy] with j hj
    rw [dist_comm]
    exact (hσK j y hj).le
  have hmeas : ∀ {g : V n → ℂ}, ContinuousOn g U → ∀ m, AEMeasurable
      (fun y => ENNReal.ofReal (‖F0 y - g y‖ ^ 2 * Real.exp (-φ m y))) (volume.restrict U) := by
    intro g hg m
    exact (ContinuousOn.aemeasurable ((((hF0.sub hg).norm).pow 2).mul (hφ m).neg.rexp)
      hU.measurableSet).ennreal_ofReal
  have hm : ∀ m, ∫⁻ y in U, ENNReal.ofReal (‖F0 y - f y‖ ^ 2 * Real.exp (-φ m y)) ≤ A := by
    intro m
    calc ∫⁻ y in U, ENNReal.ofReal (‖F0 y - f y‖ ^ 2 * Real.exp (-φ m y))
        = ∫⁻ y in U, liminf (fun j =>
            ENNReal.ofReal (‖F0 y - F (σ j) y‖ ^ 2 * Real.exp (-φ m y))) atTop := by
          refine setLIntegral_congr_fun hU.measurableSet fun y hy => ?_
          refine (Tendsto.liminf_eq ?_).symm
          exact ENNReal.tendsto_ofReal
            (((tendsto_const_nhds.sub (hlim y hy)).norm.pow 2).mul_const _)
      _ ≤ liminf (fun j => ∫⁻ y in U,
            ENNReal.ofReal (‖F0 y - F (σ j) y‖ ^ 2 * Real.exp (-φ m y))) atTop :=
          lintegral_liminf_le' fun j => hmeas (hF _).continuousOn m
      _ ≤ A := by
          refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
          filter_upwards [eventually_ge_atTop m] with j hj
          refine le_trans (setLIntegral_mono' hU.measurableSet fun y hy => ?_) (hest (σ j))
          refine ENNReal.ofReal_le_ofReal ?_
          have := hanti y hy (hj.trans (hσ j))
          gcongr
  refine ⟨f, hfd, ?_⟩
  have e : ∀ y, ENNReal.ofReal (‖F0 y - f y‖ ^ 2) * ⨆ k, ENNReal.ofReal (Real.exp (-φ k y)) =
      ⨆ k, ENNReal.ofReal (‖F0 y - f y‖ ^ 2 * Real.exp (-φ k y)) := by
    intro y
    rw [ENNReal.mul_iSup]
    exact iSup_congr fun k => (ENNReal.ofReal_mul (by positivity)).symm
  simp_rw [e]
  rw [lintegral_iSup' (hmeas hfd.continuousOn)]
  · exact iSup_le hm
  · filter_upwards [ae_restrict_mem hU.measurableSet] with y hy a b hab
    refine ENNReal.ofReal_le_ofReal ?_
    have := hanti y hy hab
    gcongr
end GlobalTheory.HormanderLimit
