-- Prove2me | solution 1 for FoundationsML.MultiClass.one_vs_all_least_squares_low_noise_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:00:13.057907+00:00
-- url     : https://prove2.me/submissions/1a1ebeb8-7375-495e-a3e9-c5cb705b7667

import Mathlib
import Theorems.hex_77.hex_18.Thm_FoundationsML_MultiClass_one_vs_all_least_squares_excess_risk_bound
import Theorems.hex_46.hex_a4.Thm_FoundationsML_MultiClass_weighted_jensen_surrogate_regret_transfer
import Theorems.hex_3d.hex_ac.Thm_FoundationsML_MultiClass_low_noise_calibration_pointwise_rate

open MeasureTheory Finset FoundationsML.MultiClass

theorem solution {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {K : ℕ} (hK : 0 < K) (η : X → Fin K → ℝ) (hη0 : ∀ x c, 0 ≤ η x c)
    (hη1 : ∀ x, ∑ c, η x c = 1) (hηm : ∀ c, Measurable fun x => η x c)
    (f : X → Fin K → ℝ)
    (T : X → Fin K) (hTm : Measurable T) (hT : ∀ x c, f x c ≤ f x (T x))
    (γ : X → ℝ) (hγm : Measurable γ) (hγ0 : ∀ x, 0 < γ x) (hγ1 : ∀ x, γ x ≤ 1)
    (hγ : ∀ x c, η x c < univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) →
      γ x ≤ univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) - η x c)
    (α : ℝ) (hα : 0 ≤ α) (hγi : Integrable (fun x => γ x ^ (-α)) μ)
    (hΔi : Integrable (fun x => ∑ c, (f x c - (2 * η x c - 1)) ^ 2) μ) :
    let ΔW : X → ℝ := fun x => ∑ c, (f x c - (2 * η x c - 1)) ^ 2
    let e : X → ℝ := fun x =>
      univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) - η x (T x)
    let cγ : ℝ := ∫ x, γ x ^ (-α) ∂μ
    ∫ x, e x ∂μ ≤ ((∫ x, ΔW x ∂μ) / 2) ^ ((α + 1) / (α + 2)) * cγ ^ (1 / (α + 2)) := by
  intro ΔW e cγ
  have hne : (univ : Finset (Fin K)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩
  have hova := one_vs_all_least_squares_excess_risk_bound μ hK η hη0 hη1 hηm f T hTm hT
  dsimp only at hova
  have hpt : ∀ x, 0 ≤ e x ∧ 2 * e x ^ 2 ≤ ΔW x := hova.2.1
  have hΔ0 : ∀ x, 0 ≤ ΔW x := fun x => sum_nonneg fun c _ => sq_nonneg _
  -- measurability of e
  have hηM : Measurable η := measurable_pi_iff.2 hηm
  have hMm : Measurable fun x => univ.sup' hne (η x) := by
    have : (fun x => univ.sup' hne (η x)) = univ.sup' hne (fun c x => η x c) := by
      funext x; rw [Finset.sup'_apply]
    rw [this]; exact Finset.measurable_sup' hne fun c _ => hηm c
  have hTe : Measurable fun x => η x (T x) := by
    have : (fun x => η x (T x)) = fun x => ∑ c, (if T x = c then η x c else 0) := by
      funext x; rw [Finset.sum_ite_eq]; simp
    rw [this]
    refine Finset.measurable_sum _ fun c _ => ?_
    exact Measurable.ite (hTm (measurableSet_singleton c)) (hηm c) measurable_const
  have hem : Measurable e := hMm.sub hTe
  have he1 : ∀ x, e x ≤ 1 := by
    intro x
    have h1 : univ.sup' hne (η x) ≤ 1 := by
      refine Finset.sup'_le _ _ fun c _ => ?_
      rw [← hη1 x]
      exact Finset.single_le_sum (fun k _ => hη0 x k) (mem_univ c)
    have := hη0 x (T x)
    show univ.sup' hne (η x) - η x (T x) ≤ 1
    linarith
  have hei : Integrable e μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hem.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hpt x).1]; exact he1 x
  -- cγ ≥ 1
  have hγa1 : ∀ x, 1 ≤ γ x ^ (-α) :=
    fun x => Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hγ0 x) (hγ1 x) (by linarith)
  have hcγ1 : 1 ≤ cγ := by
    have := integral_mono (integrable_const (1 : ℝ)) hγi (fun x => hγa1 x)
    simpa using this
  have hcγ : 0 < cγ := by linarith
  -- the weight v
  set v : X → ℝ := fun x => γ x ^ (-α) / cγ with hv
  have hv0 : ∀ x, 0 < v x := fun x => div_pos (by linarith [hγa1 x]) hcγ
  have hvi : Integrable v μ := hγi.div_const cγ
  have hv1 : ∫ x, v x ∂μ = 1 := by
    rw [hv, integral_div]; exact div_self hcγ.ne'
  -- the convex function ζ
  set cφ : ℝ := Real.sqrt (1 / 2) with hcφ
  have hcφ2 : cφ ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hcφ0 : 0 < cφ := Real.sqrt_pos.2 (by norm_num)
  set p : ℝ := (α + 2) / (α + 1) with hp
  have hα1 : 0 < α + 1 := by linarith
  have hp1 : 1 ≤ p := by rw [hp, le_div_iff₀ hα1]; linarith
  set C : ℝ := (cγ ^ (-(1 / (α + 1)))) / cφ ^ 2 with hC
  have hC0 : 0 < C := div_pos (Real.rpow_pos_of_pos hcγ _) (by positivity)
  set ζ : ℝ → ℝ := fun ε => ε ^ p * cγ ^ (-(1 / (α + 1))) / cφ ^ 2 with hζ
  have hζC : ∀ ε, ζ ε = C * ε ^ p := fun ε => by simp only [hζ, hC]; ring
  have hζ0 : ∀ ε, 0 ≤ ε → 0 ≤ ζ ε := fun ε hε => by
    rw [hζC]; exact mul_nonneg hC0.le (Real.rpow_nonneg hε _)
  have hconv : ConvexOn ℝ (Set.Ici 0) ζ := by
    have := (convexOn_rpow hp1).smul hC0.le
    refine this.congr fun ε _ => ?_
    simp [hζC, smul_eq_mul]
  -- pointwise inequality
  have hptw : ∀ x, v x * ζ (e x / v x) ≤ ΔW x := by
    intro x
    rcases (hpt x).1.eq_or_lt with h0 | hpos
    · rw [← h0, zero_div]
      have : ζ 0 = 0 := by
        rw [hζC, Real.zero_rpow (by linarith), mul_zero]
      rw [this, mul_zero]; exact hΔ0 x
    · have hlt : η x (T x) < univ.sup' hne (η x) := by
        have : 0 < univ.sup' hne (η x) - η x (T x) := hpos
        linarith
      have hγe : γ x ≤ e x := hγ x (T x) hlt
      have key := low_noise_calibration_pointwise_rate α cγ cφ (γ x) (e x) (e x / v x) (ΔW x)
        hα hcγ hcφ0 (hγ0 x) hγe (div_nonneg hpos.le (hv0 x).le)
        (by rw [hcφ2]; nlinarith [(hpt x).2])
        (by rw [div_mul_cancel₀ _ (hv0 x).ne'])
      have key' : ζ (e x / v x) ≤ ΔW x / v x := key
      rw [le_div_iff₀ (hv0 x)] at key'
      linarith
  -- integrability of the weighted term
  have hζm : Measurable ζ := by
    simp only [hζ]
    exact ((measurable_id.pow_const p).mul_const _).div_const _
  have hvm : Measurable v := ((hγm.pow_const (-α)).div_const cγ)
  have hζi : Integrable (fun x => v x * ζ (e x / v x)) μ := by
    refine Integrable.mono' hΔi (hvm.mul (hζm.comp (hem.div hvm))).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hv0 x).le
      (hζ0 _ (div_nonneg (hpt x).1 (hv0 x).le)))]
    exact hptw x
  have hJ := weighted_jensen_surrogate_regret_transfer μ e v ΔW ζ (fun x => (hpt x).1) hv0 hv1
    hei hvi hΔi hζi hconv hptw
  -- conclude
  set E : ℝ := ∫ x, e x ∂μ with hE
  set D : ℝ := ∫ x, ΔW x ∂μ with hD
  have hE0 : 0 ≤ E := integral_nonneg fun x => (hpt x).1
  have hD0 : 0 ≤ D := integral_nonneg hΔ0
  have h1 : E ^ p ≤ D / 2 * cγ ^ (1 / (α + 1)) := by
    have hJ' : E ^ p * cγ ^ (-(1 / (α + 1))) / cφ ^ 2 ≤ D := hJ
    rw [hcφ2, Real.rpow_neg hcγ.le] at hJ'
    have hpos : 0 < cγ ^ (1 / (α + 1)) := Real.rpow_pos_of_pos hcγ _
    have : E ^ p = (E ^ p * (cγ ^ (1 / (α + 1)))⁻¹ / (1 / 2)) * (1 / 2) * cγ ^ (1 / (α + 1)) := by
      field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_right hJ' (by positivity : (0:ℝ) ≤ 1 / 2 * cγ ^ (1 / (α + 1)))
    linarith
  have hq : 0 < (α + 1) / (α + 2) := div_pos hα1 (by linarith)
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hE0 _) h1 hq.le
  have hpq : p * ((α + 1) / (α + 2)) = 1 := by
    rw [hp]; field_simp
  rw [← Real.rpow_mul hE0, hpq, Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hcγ.le _), ← Real.rpow_mul hcγ.le] at h2
  have h3 : 1 / (α + 1) * ((α + 1) / (α + 2)) = 1 / (α + 2) := by
    field_simp
  rw [h3] at h2
  exact h2
