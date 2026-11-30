-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_standing_mean_triplet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:02:41.659139+00:00
-- url     : https://prove2.me/submissions/e5c38fc9-a53f-40c4-adc3-62a39d1484bb

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib
import Theorems.hex_ec.hex_bf.Thm_AvramDividend_Classical_avram_ja18_standing_X_integrable_fixedtime
import Theorems.hex_f4.hex_0a.Thm_AvramDividend_Classical_avram_ja18g_original_X_abs_plus_exp2_integrable
import Theorems.hex_1f.hex_e8.Thm_AvramDividend_Classical_avram_ja18g_original_laplace_moment_quotient_of_psi_slope
import Theorems.hex_47.hex_c6.Thm_AvramDividend_Classical_avram_ja18g_original_laplace_quotient_integral_normalisation
import Theorems.hex_0e.hex_75.Thm_AvramDividend_Classical_avram_ja18g_original_large_negative_signed_mark_integrable
import Theorems.hex_42.hex_f8.Thm_AvramDividend_Classical_avram_ja18g_original_small_negative_exp_quotient_zero
import Theorems.hex_08.hex_fd.Thm_AvramDividend_Classical_avram_ja18g_scalar_exp_quotient_uniform_bound
import Theorems.hex_8d.hex_05.Thm_AvramDividend_Classical_avram_ja18g_scalar_exponential_quotient_right_tendsto
import Theorems.hex_78.hex_50.Thm_AvramDividend_Classical_exp_compensated_jump_integrable_levy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Identify the original first moment for every Lévy measure under Standing. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) :
    ∀ t : ℝ≥0,
      (∫ ω, X.X t ω ∂P) =
        (t : ℝ) * (X.c + (∫ z in Iic (-1 : ℝ), z ∂X.ν)) := by
  have hDom : ∀ t : ℝ≥0,
        let F : ℝ → Ω → ℝ := fun θ ω =>
          (Real.exp (θ * X.X t ω) - 1) / θ
        ∃ bound : Ω → ℝ,
          Integrable bound P ∧
          (∀ᶠ θ in nhdsWithin (0 : ℝ) (Ioi 0),
            AEStronglyMeasurable (F θ) P) ∧
          (∀ᶠ θ in nhdsWithin (0 : ℝ) (Ioi 0),
            ∀ᵐ ω ∂P, ‖F θ ω‖ ≤ bound ω) ∧
          (∀ᶠ θ in nhdsWithin (0 : ℝ) (Ioi 0),
            ((∫ ω, Real.exp (θ * X.X t ω) ∂P) - 1) / θ =
              ∫ ω, F θ ω ∂P) := by
    intro t
    letI : IsProbabilityMeasure P := X.isProbability
    let bound : Ω → ℝ := fun ω =>
      |X.X t ω| + 1 + Real.exp (2 * X.X t ω)
    have hEnv := avram_ja18g_original_X_abs_plus_exp2_integrable X hX t
    have hBoundInt : Integrable bound P := by
      have hh : Integrable (fun ω =>
          (|X.X t ω| + Real.exp (2 * X.X t ω)) + 1) P :=
        hEnv.add (integrable_const (1 : ℝ))
      convert hh using 1
      funext ω
      dsimp [bound]
      ring
    have hXInt := avram_ja18_standing_X_integrable_fixedtime X hX t
    have hMeas (θ : ℝ) : AEStronglyMeasurable
        (fun ω => (Real.exp (θ * X.X t ω) - 1) / θ) P := by
      have hc : Continuous (fun y : ℝ => (Real.exp (θ * y) - 1) / θ) := by
        fun_prop
      exact (hc.measurable.comp_aemeasurable hXInt.aemeasurable).aestronglyMeasurable
    have hpos : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Ioi 0), 0 < θ := by
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact hθ
    have hsmall : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Ioi 0), θ ≤ 1 := by
      have hh : Iio (1 : ℝ) ∈ nhds (0 : ℝ) := Iio_mem_nhds (by norm_num)
      filter_upwards [nhdsWithin_le_nhds hh] with θ hθ
      exact hθ.le
    refine ⟨bound, hBoundInt, ?_, ?_, ?_⟩
    · exact Filter.Eventually.of_forall hMeas
    · filter_upwards [hpos, hsmall] with θ hθ hθ1
      filter_upwards [] with ω
      simpa only [Real.norm_eq_abs, bound] using
        (avram_ja18g_scalar_exp_quotient_uniform_bound (X.X t ω) θ hθ hθ1)
    · filter_upwards [hpos] with θ hθ
      exact avram_ja18g_original_laplace_quotient_integral_normalisation X t θ hθ
  have hAnalytic : ∀ t : ℝ≥0,
        Filter.Tendsto
          (fun θ : ℝ =>
            ((∫ ω, Real.exp (θ * X.X t ω) ∂P) - 1) / θ)
          (nhdsWithin (0 : ℝ) (Ioi 0))
          (nhds (∫ ω, X.X t ω ∂P)) := by
    intro t
    let F : ℝ → Ω → ℝ := fun θ ω =>
      (Real.exp (θ * X.X t ω) - 1) / θ
    obtain ⟨bound, hBoundInt, hMeas, hBound, hNormal⟩ :=
      hDom t
    have hPoint : ∀ᵐ ω ∂P,
        Tendsto (fun θ : ℝ => F θ ω)
          (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (X.X t ω)) := by
      filter_upwards [] with ω
      exact avram_ja18g_scalar_exponential_quotient_right_tendsto (X.X t ω)
    have hIntegral :=
      tendsto_integral_filter_of_dominated_convergence
        bound hMeas hBound hBoundInt hPoint
    exact hIntegral.congr' (hNormal.mono fun θ hθ => hθ.symm)
  have hLarge : Filter.Tendsto
        (fun θ : ℝ =>
          (∫ z in Iic (-1 : ℝ), Real.exp (θ * z) - 1 ∂X.ν) / θ)
        (nhdsWithin (0 : ℝ) (Ioi 0))
        (nhds (∫ z in Iic (-1 : ℝ), z ∂X.ν)) := by
    let B : Set ℝ := Iic (-1 : ℝ)
    let l : Filter ℝ := nhdsWithin (0 : ℝ) (Ioi 0)
    let F : ℝ → ℝ → ℝ := fun θ z => (Real.exp (θ * z) - 1) / θ
    have hFmeas : ∀ᶠ θ in l,
        AEStronglyMeasurable (F θ) (X.ν.restrict B) := by
      exact Filter.Eventually.of_forall (fun θ => by
        dsimp [F]
        fun_prop)
    have hKint : Integrable (fun z : ℝ => |z|) (X.ν.restrict B) := by
      simpa only [B, Real.norm_eq_abs] using
        (avram_ja18g_original_large_negative_signed_mark_integrable X hX).norm
    have hpos : ∀ᶠ θ in l, 0 < θ := by
      filter_upwards [self_mem_nhdsWithin] with θ hθpos
      exact hθpos
    have hDom : ∀ᶠ θ in l,
        ∀ᵐ z ∂X.ν.restrict B, ‖F θ z‖ ≤ |z| := by
      filter_upwards [hpos] with θ hθpos
      filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
      have hzneg : z ≤ 0 := le_trans hz (by norm_num)
      have htz : θ * z ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hθpos.le hzneg
      have he : Real.exp (θ * z) ≤ 1 := by
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr htz
      have he' : 1 - Real.exp (θ * z) ≤ -(θ * z) := by
        nlinarith [Real.add_one_le_exp (θ * z)]
      dsimp [F]
      rw [abs_div, abs_of_pos hθpos,
        abs_of_nonpos (sub_nonpos.mpr he), abs_of_nonpos hzneg]
      apply (div_le_iff₀ hθpos).2
      nlinarith [he']
    have hPoint : ∀ᵐ z ∂X.ν.restrict B,
        Tendsto (fun θ => F θ z) l (nhds z) := by
      exact Filter.Eventually.of_forall (fun z => by
        exact avram_ja18g_scalar_exponential_quotient_right_tendsto z)
    have hDCT := tendsto_integral_filter_of_dominated_convergence
      (μ := X.ν.restrict B) (fun z : ℝ => |z|)
      hFmeas hDom hKint hPoint
    simpa only [F, B, integral_div] using hDCT
  have hSplit : ∀ (θ : ℝ) (hθ : 0 ≤ θ),
      X.ψ θ =
        X.c * θ + X.σ ^ 2 * θ ^ 2 / 2 +
        (∫ z in Ioo (-1 : ℝ) 0,
          Real.exp (θ * z) - 1 - θ * z ∂X.ν) +
        (∫ z in Iic (-1 : ℝ), Real.exp (θ * z) - 1 ∂X.ν) := by
    intro θ hθ
    let S : Set ℝ := Ioo (-1 : ℝ) 0
    let B : Set ℝ := Iic (-1 : ℝ)
    let f : ℝ → ℝ := fun z =>
      Real.exp (θ * z) - 1 -
        θ * z * (Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) z
    have hfi : IntegrableOn f (Iio (0 : ℝ)) X.ν := by
      exact exp_compensated_jump_integrable_levy X θ hθ
    have hSsub : S ⊆ Iio (0 : ℝ) := fun z hz => hz.2
    have hBsub : B ⊆ Iio (0 : ℝ) := by
      intro z hz
      change z ≤ (-1 : ℝ) at hz
      exact lt_of_le_of_lt hz (by norm_num)
    have hS : IntegrableOn f S X.ν := hfi.mono_set hSsub
    have hB : IntegrableOn f B X.ν := hfi.mono_set hBsub
    have hdis : Disjoint S B := by
      apply disjoint_left.mpr
      intro z hzS hzB
      change z ≤ (-1 : ℝ) at hzB
      exact (not_le_of_gt hzS.1) hzB
    have hun : S ∪ B = Iio (0 : ℝ) := by
      ext z
      simp only [S, B, mem_union, mem_Ioo, mem_Iic, mem_Iio]
      constructor
      · rintro (h | h)
        · exact h.2
        · exact lt_of_le_of_lt h (by norm_num)
      · intro hz
        by_cases h : z ≤ -1
        · exact Or.inr h
        · exact Or.inl ⟨lt_of_not_ge h, hz⟩
    have hsplit :
        (∫ z in Iio (0 : ℝ), f z ∂X.ν) =
          (∫ z in S, f z ∂X.ν) + (∫ z in B, f z ∂X.ν) := by
      rw [← hun]
      exact setIntegral_union hdis measurableSet_Iic hS hB
    have hs : (∫ z in S, f z ∂X.ν) =
        (∫ z in S, Real.exp (θ * z) - 1 - θ * z ∂X.ν) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro z hz
      have hm : z ∈ Ioo (-1 : ℝ) 1 :=
        ⟨hz.1, lt_trans hz.2 (by norm_num)⟩
      simp [f, Set.indicator_of_mem hm]
    have hb : (∫ z in B, f z ∂X.ν) =
        (∫ z in B, Real.exp (θ * z) - 1 ∂X.ν) := by
      apply setIntegral_congr_fun measurableSet_Iic
      intro z hz
      change z ≤ (-1 : ℝ) at hz
      have hn : z ∉ Ioo (-1 : ℝ) 1 :=
        fun hh => (not_le_of_gt hh.1) hz
      simp [f, Set.indicator_of_notMem hn]
    change X.c * θ + X.σ ^ 2 * θ ^ 2 / 2 +
        (∫ z in Iio (0 : ℝ), f z ∂X.ν) = _
    rw [hsplit, hs, hb]
    ring
  have hPsi : Filter.Tendsto (fun θ : ℝ => X.ψ θ / θ)
        (nhdsWithin (0 : ℝ) (Ioi 0))
        (nhds (X.c + (∫ z in Iic (-1 : ℝ), z ∂X.ν))) := by
    let l : Filter ℝ := nhdsWithin (0 : ℝ) (Ioi 0)
    let small : ℝ → ℝ := fun θ =>
      ∫ z in Ioo (-1 : ℝ) 0, Real.exp (θ * z) - 1 - θ * z ∂X.ν
    let large : ℝ → ℝ := fun θ =>
      ∫ z in Iic (-1 : ℝ), Real.exp (θ * z) - 1 ∂X.ν
    have hθ : Tendsto (fun θ : ℝ => θ) l (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hσ : Tendsto
        (fun θ : ℝ => X.σ ^ 2 * θ / 2) l (nhds 0) := by
      simpa using ((tendsto_const_nhds.mul hθ).div_const (2 : ℝ))
    have hs : Tendsto (fun θ => small θ / θ) l (nhds 0) := by
      exact avram_ja18g_original_small_negative_exp_quotient_zero X
    have hb : Tendsto (fun θ => large θ / θ) l
        (nhds (∫ z in Iic (-1 : ℝ), z ∂X.ν)) := by
      exact hLarge
    have hsum : Tendsto
        (fun θ => ((X.c + X.σ ^ 2 * θ / 2) + small θ / θ) + large θ / θ)
        l (nhds (X.c + (∫ z in Iic (-1 : ℝ), z ∂X.ν))) := by
      convert (((tendsto_const_nhds.add hσ).add hs).add hb) using 1
      simp
    apply hsum.congr'
    filter_upwards [self_mem_nhdsWithin] with θ hθpos
    change (0 : ℝ) < θ at hθpos
    have hsplit :=
      hSplit θ hθpos.le
    change ((X.c + X.σ ^ 2 * θ / 2) + small θ / θ) +
      large θ / θ = X.ψ θ / θ
    rw [hsplit]
    dsimp [small, large]
    field_simp [ne_of_gt hθpos]
  intro t
  exact tendsto_nhds_unique (hAnalytic t)
    (avram_ja18g_original_laplace_moment_quotient_of_psi_slope X t _ hPsi)
