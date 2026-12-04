-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_div_nb
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T19:42:14.933753+00:00
-- url     : https://prove2.me/submissions/e008b378-a640-4467-ab43-b442495a1faf

import Mathlib
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_e5.hex_27.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_unbounded_triplet_eq
import Theorems.hex_46.hex_e5.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_unbounded_superlinear
import Theorems.hex_a1.hex_be.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_exponent_atTop
import Theorems.hex_e2.hex_c2.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_unbounded_norm_lower
import Theorems.hex_eb.hex_9c.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_unbounded_jump_split_integrable_v2
import Theorems.hex_77.hex_b9.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_unbounded_compensated_integrable
import Theorems.hex_c7.hex_00.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_initialValue_v2
import Theorems.hex_f6.hex_4a.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_jumpRemainder
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08
open Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution :
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ),
    IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
    HasSourceScaleFamily ψ W →
    ∀ q : ℝ, 0 ≤ q →
      ¬ HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure →
      D.gaussianCoefficient = 0 →
      Tendsto (fun β : ℝ => ((2 * β) ^ 2 * (ψ (2 * β) - q)⁻¹ - (2 * β) * W q 0)
        - 4 * Real.exp (-4) * (β ^ 2 * (ψ β - q)⁻¹ - β * W q 0)) atTop atTop := by
  intro Ω _mΩ P _hP D ψ W hψ hW q hq hNBV hσ0
  set ν := D.triplet.levyMeasure with hνdef
  set a := D.triplet.drift with hadef
  set σ := D.gaussianCoefficient with hσdef
  obtain ⟨hPhi, _hWneg, hWnn, hWcont, hWmono, hLap⟩ := hW q hq
  have hPhi0 : 0 ≤ Phi ψ q := hPhi.2.1.1
  have hLap' : ∀ β : ℝ, Phi ψ q < β →
      IntegrableOn (fun x : ℝ => Real.exp (-β * x) * W q x) (Set.Ioi (0 : ℝ)) volume ∧
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * W q x ∂volume) = (ψ β - q)⁻¹ :=
    fun β hβ => hLap β (le_trans hPhi0 hβ.le) hβ
  -- the compensated jump integral is o(β^2)
  have hC3 : Tendsto (fun β : ℝ => (∫ y in Set.Iio (0 : ℝ),
        (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν) / β ^ 2)
      atTop (𝓝 0) :=
    Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_jumpRemainder ν D.negativeJumps
      D.triplet.levyMeasure_isLevyMeasure.2
  -- ψ β / β^2 → σ^2 / 2, from the triplet identity
  have hψ2 : Tendsto (fun β : ℝ => ψ β / β ^ 2) atTop (𝓝 (σ ^ 2 / 2)) := by
    have hcongr : ∀ᶠ β in atTop, ψ β / β ^ 2
        = a / β + σ ^ 2 / 2 + (∫ y in Set.Iio (0 : ℝ),
            (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν) / β ^ 2 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
      have hβ0 : (0 : ℝ) < β := by linarith
      have h := Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_unbounded_triplet_eq
        P D ψ hψ β hβ0
      have hJ : ∫ y in Set.Iio (0 : ℝ),
            (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) / β ∂ν
          = (∫ y in Set.Iio (0 : ℝ),
            (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν) / β := by
        simp only [div_eq_mul_inv, MeasureTheory.integral_mul_const]
      rw [hJ] at h
      have h2 : ψ β / β ^ 2 = (ψ β / β) / β := by
        rw [pow_two, div_div]
      rw [h2, h]
      field_simp
      ring
    have hlim : Tendsto (fun β : ℝ => a / β + σ ^ 2 / 2
        + (∫ y in Set.Iio (0 : ℝ),
            (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν) / β ^ 2)
        atTop (𝓝 (0 + σ ^ 2 / 2 + 0)) :=
      ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).add hC3
    have hcongr' : (fun β : ℝ => ψ β / β ^ 2) =ᶠ[atTop]
        (fun β : ℝ => a / β + σ ^ 2 / 2 + (∫ y in Set.Iio (0 : ℝ),
            (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν) / β ^ 2) :=
      hcongr
    exact Tendsto.congr' hcongr'.symm (by simpa using hlim)
  -- site A shared asymptotics (copied from the accepted v3 sketch, σ = 0 branch)
  have hψtop : Tendsto (fun β : ℝ => ψ β / β) atTop atTop := by
    refine tendsto_atTop.2 (fun C => ?_)
    obtain ⟨β, _hβ1, hβ⟩ :=
      Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_unbounded_superlinear
        P D ψ hψ hNBV C
    exact eventually_atTop.2 ⟨β, fun θ hθ => le_of_lt (hβ θ hθ)⟩
  have hβG0 : Tendsto (fun β : ℝ => β * (ψ β - q)⁻¹) atTop (𝓝 0) := by
    have hden : Tendsto (fun β : ℝ => ψ β / β - q / β) atTop atTop := by
      refine tendsto_atTop.2 (fun C => ?_)
      have h1 : ∀ᶠ β in atTop, C + 1 ≤ ψ β / β := tendsto_atTop.1 hψtop (C + 1)
      filter_upwards [h1, eventually_ge_atTop (max q 1)] with β h1β h2β
      have hβ0 : (0 : ℝ) < β := by
        have := le_trans (le_max_right q 1) h2β
        linarith
      have hqβ : q / β ≤ 1 :=
        (div_le_one hβ0).2 (le_trans (le_max_left q 1) h2β)
      linarith
    have hinv := hden.inv_tendsto_atTop
    refine Tendsto.congr' ?_ hinv
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    have hβ0 : (0 : ℝ) < β := by linarith
    have e1 : ψ β / β - q / β = (ψ β - q) / β := by
      rw [sub_div]
    show (ψ β / β - q / β)⁻¹ = β * (ψ β - q)⁻¹
    rw [e1, inv_div, div_eq_mul_inv]
  have hW0 : W q 0 = 0 :=
    Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_initialValue_v2 (W q) (Phi ψ q)
      (fun β => (ψ β - q)⁻¹) 0 hWnn hWcont hWmono hLap' hβG0
  have hψ2' : Tendsto (fun β : ℝ => ψ β / β ^ 2) atTop (𝓝 0) := by
    simpa [hσ0] using hψ2
  have hlim0 : Tendsto (fun β : ℝ => (ψ β - q) / β ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun β : ℝ => ψ β / β ^ 2 - q / β ^ 2) atTop (𝓝 0) := by
      have h := hψ2'.sub
        ((tendsto_const_nhds (x := q)).div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)))
      simpa using h
    refine Tendsto.congr' ?_ h1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β _hβ
    rw [sub_div]
  have hpos : ∀ᶠ β in atTop, (0 : ℝ) < (ψ β - q) / β ^ 2 ∧ (1 : ℝ) ≤ β := by
    have hψat := Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_exponent_atTop
      Ω P D ψ hψ
    filter_upwards [hψat.eventually (eventually_ge_atTop (q + 1)),
      eventually_ge_atTop (1 : ℝ)] with β h1 h2
    have hβ0 : (0 : ℝ) < β := by linarith
    exact ⟨div_pos (by linarith) (pow_pos hβ0 2), h2⟩
  have hRtop' : Tendsto (fun β : ℝ => β ^ 2 / (ψ β - q)) atTop atTop := by
    refine tendsto_atTop.2 (fun M => ?_)
    by_cases hM : M ≤ 0
    · filter_upwards [hpos] with β hβ
      have hβ0 : (0 : ℝ) < β := by linarith [hβ.2]
      have hψq : (0 : ℝ) < ψ β - q := by
        have h3 : (ψ β - q) = ((ψ β - q) / β ^ 2) * β ^ 2 :=
          (div_mul_cancel₀ _ (pow_ne_zero 2 hβ0.ne')).symm
        rw [h3]
        exact mul_pos hβ.1 (pow_pos hβ0 2)
      exact le_trans hM (le_of_lt (div_pos (pow_pos hβ0 2) hψq))
    · have hM0 : (0 : ℝ) < M := not_le.1 hM
      obtain ⟨B, hB⟩ := Metric.tendsto_atTop.1 hlim0 (1 / (M + 1))
        (div_pos one_pos (by linarith [hM0] : (0 : ℝ) < M + 1))
      filter_upwards [eventually_ge_atTop B, hpos] with β hBβ hβ
      have hβ0 : (0 : ℝ) < β := by linarith [hβ.2]
      have hdist := hB β hBβ
      rw [Real.dist_eq, sub_zero, abs_of_pos hβ.1] at hdist
      have e1 : β ^ 2 / (ψ β - q) = ((ψ β - q) / β ^ 2)⁻¹ := by
        rw [inv_div]
      rw [e1]
      have h2 : ((1 : ℝ) / (M + 1))⁻¹ < ((ψ β - q) / β ^ 2)⁻¹ :=
        (inv_lt_inv₀ (div_pos one_pos (by linarith [hM0] : (0 : ℝ) < M + 1)) hβ.1).2 hdist
      have h3 : ((1 : ℝ) / (M + 1))⁻¹ = M + 1 := by
        rw [one_div, inv_inv]
      linarith
  have hRtop : Tendsto (fun β : ℝ => β ^ 2 * (ψ β - q)⁻¹) atTop atTop := by
    refine Tendsto.congr' ?_ hRtop'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β _hβ
    rw [div_eq_mul_inv]
  -- Lévy integrability data
  have hμ : Integrable (fun y : ℝ => min 1 (y ^ 2)) ν := by
    refine ⟨?_, ?_⟩
    · exact (measurable_const.min (measurable_id.pow_const 2)).aestronglyMeasurable
    · rw [MeasureTheory.hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall (fun y => le_min zero_le_one (sq_nonneg y)))]
      exact D.triplet.levyMeasure_isLevyMeasure.2
  have hMfin : ν (Set.Iic (-1 : ℝ)) < ⊤ := by
    have h1 : ν (Set.Iic (-1 : ℝ))
        = ∫⁻ y in Set.Iic (-1 : ℝ), ENNReal.ofReal (min 1 (y ^ 2)) ∂ν := by
      rw [← MeasureTheory.setLIntegral_one (Set.Iic (-1 : ℝ))]
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Iic (fun y hy => ?_)
      have hy2 : (1 : ℝ) ≤ y ^ 2 := by
        have hy' : y ≤ -1 := hy
        have h3 : (1 : ℝ) ≤ |y| := le_abs.2 (Or.inr (by linarith))
        calc (1 : ℝ) = 1 ^ 2 := by norm_num
          _ ≤ |y| ^ 2 := pow_le_pow_left₀ (by norm_num) h3 2
          _ = y ^ 2 := sq_abs y
      simp [min_eq_left hy2]
    rw [h1]
    exact lt_of_le_of_lt (MeasureTheory.setLIntegral_le_lintegral _ _)
      D.triplet.levyMeasure_isLevyMeasure.2
  set M : ℝ := (ν (Set.Iic (-1 : ℝ))).toReal with hMdef
  have hMnn : 0 ≤ M := ENNReal.toReal_nonneg
  have hMeq : (∫ y in Set.Iic (-1 : ℝ), (1 : ℝ) ∂ν) = M := by
    rw [MeasureTheory.setIntegral_const]
    show (ν (Set.Iic (-1 : ℝ))).toReal • (1 : ℝ) = M
    rw [smul_eq_mul, mul_one]
  have hIntI1 : ∀ θ : ℝ, 0 ≤ θ → IntegrableOn
      (fun y : ℝ => Real.exp (θ * y) - 1 - θ * y) (Set.Ioo (-1 : ℝ) 0) ν := by
    intro θ hθ
    have h : IntegrableOn (fun y : ℝ => Real.exp (θ * y) - 1
        - θ * y * (Set.Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y)
        (Set.Ioo (-1 : ℝ) 0) ν :=
      (Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_unbounded_compensated_integrable
        ν hμ θ hθ).mono_set Set.Ioo_subset_Iio_self
    refine h.congr_fun_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y hy
    have hy1 : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hy.1, lt_trans hy.2 zero_lt_one⟩
    rw [Set.indicator_of_mem hy1]
    simp
  have hIntI2 : ∀ θ : ℝ, 0 < θ → IntegrableOn
      (fun y : ℝ => (Real.exp (θ * y) - 1) / θ) (Set.Iic (-1 : ℝ)) ν := by
    intro θ hθ
    have h := (Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_unbounded_compensated_integrable
      ν hμ θ hθ.le).mono_set (Set.Iic_subset_Iio.2 (by norm_num : (-1 : ℝ) < 0))
    have h2 : IntegrableOn (fun y : ℝ => Real.exp (θ * y) - 1) (Set.Iic (-1 : ℝ)) ν := by
      refine h.congr_fun_ae ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iic] with y hy
      have hy1 : y ∉ Set.Ioo (-1 : ℝ) 1 := by
        simp only [Set.mem_Ioo, not_and, not_lt]
        exact fun hlt => absurd hlt (not_lt.2 hy)
      rw [Set.indicator_of_notMem hy1]
      simp
    exact h2.div_const θ
  have hI2le : ∀ θ : ℝ, 0 < θ →
      ∫ y in Set.Iic (-1 : ℝ), (Real.exp (θ * y) - 1) / θ ∂ν ≤ 0 := by
    intro θ hθ
    refine MeasureTheory.setIntegral_nonpos measurableSet_Iic (fun y hy => ?_)
    have hyθ : θ * y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hθ.le (le_trans hy (by norm_num))
    have h1 : Real.exp (θ * y) ≤ 1 := Real.exp_le_one_iff.2 hyθ
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hθ.le
  -- pointwise doubling inequality on the compensated integrand
  have hpt : ∀ t : ℝ, 0 ≤ t →
      Real.exp (-(2 * t)) - 1 + 2 * t ≤ 20 * (Real.exp (-t) - 1 + t) := by
    intro t ht
    have hL1 : Real.exp (-t) * t ^ 2 / 2 ≤ Real.exp (-t) - 1 + t := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun s : ℝ => s + Real.exp (-s))
          (1 - Real.exp (-x)) x := by
        intro x _
        have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-x)) x := by
          have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg (x : ℝ))
          have e2 : Real.exp (-x) * -1 = -Real.exp (-x) := by ring
          rw [e2] at h
          exact h
        have h2 := (hasDerivAt_id x).add h1
        have e : (1 : ℝ) + -Real.exp (-x) = 1 - Real.exp (-x) := by ring
        rwa [e] at h2
      have hInt : ∫ s in (0 : ℝ)..t, (1 - Real.exp (-s))
          = Real.exp (-t) - 1 + t := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 t)
        rw [h]
        simp only [neg_zero, Real.exp_zero]
        ring
      have hmono : ∫ s in (0 : ℝ)..t, (s * Real.exp (-t))
          ≤ ∫ s in (0 : ℝ)..t, (1 - Real.exp (-s)) := by
        refine intervalIntegral.integral_mono_ae_restrict ht
          ((continuous_id.mul continuous_const).intervalIntegrable 0 t)
          ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 t) ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hs
        have hs0 : (0 : ℝ) ≤ s := hs.1
        have hst : s ≤ t := hs.2
        have e1 : s * Real.exp (-s) ≤ 1 - Real.exp (-s) := by
          have h := Real.add_one_le_exp s
          have e2 : Real.exp (-s) * (s + 1) ≤ Real.exp (-s) * Real.exp s :=
            mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
          have e3 : Real.exp (-s) * Real.exp s = 1 := by
            rw [← Real.exp_add]
            simp
          rw [e3] at e2
          have e4 : Real.exp (-s) * (s + 1) = s * Real.exp (-s) + Real.exp (-s) := by ring
          rw [e4] at e2
          linarith
        have e5 : s * Real.exp (-t) ≤ s * Real.exp (-s) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hs0
        linarith
      have hval : ∫ s in (0 : ℝ)..t, (s * Real.exp (-t)) = Real.exp (-t) * t ^ 2 / 2 := by
        rw [intervalIntegral.integral_mul_const, integral_id]
        ring
      linarith [hmono, hval, hInt]
    have hident : Real.exp (-(2 * t)) - 1 + 2 * t
        = (1 - Real.exp (-t)) ^ 2 + 2 * (Real.exp (-t) - 1 + t) := by
      have e1 : Real.exp (-(2 * t)) = (Real.exp (-t)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [e1]
      ring
    have hsq : (1 - Real.exp (-t)) ^ 2 ≤ 18 * (Real.exp (-t) - 1 + t) := by
      have hnn : (0 : ℝ) ≤ Real.exp (-t) - 1 + t :=
        le_trans (by positivity) hL1
      have h1e : (0 : ℝ) ≤ 1 - Real.exp (-t) := by
        have h : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        linarith
      rcases le_or_gt t 2 with ht2 | ht2
      · have hle1 : 1 - Real.exp (-t) ≤ t := by
          have h := Real.add_one_le_exp (-t)
          linarith
        have hsq1 : (1 - Real.exp (-t)) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ h1e hle1 2
        have hsq2 : t ^ 2 ≤ 18 * (Real.exp (-t) - 1 + t) := by
          have he1 : Real.exp t ≤ 7.4 := by
            have h2 : Real.exp t ≤ Real.exp 2 := Real.exp_le_exp.2 ht2
            have h3 : Real.exp 2 = (Real.exp 1) ^ 2 := by
              rw [← Real.exp_nat_mul]
              congr 1
              norm_num
            have h4 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
            have h6 : (Real.exp 1) ^ 2 < (2.7182818286 : ℝ) ^ 2 :=
              pow_lt_pow_left₀ h4 (Real.exp_nonneg 1) (by norm_num)
            have h7 : (2.7182818286 : ℝ) ^ 2 < 7.4 := by norm_num
            linarith [h2, h3, h6, h7]
          have h6 : t ^ 2 = Real.exp t * (Real.exp (-t) * t ^ 2) := by
            have e : Real.exp t * Real.exp (-t) = 1 := by
              rw [← Real.exp_add]
              simp
            calc t ^ 2 = (Real.exp t * Real.exp (-t)) * t ^ 2 := by rw [e]; ring
              _ = Real.exp t * (Real.exp (-t) * t ^ 2) := by ring
          have h7 : Real.exp (-t) * t ^ 2 ≤ 2 * (Real.exp (-t) - 1 + t) := by
            linarith [hL1]
          have h8 : Real.exp t * (Real.exp (-t) * t ^ 2)
              ≤ 7.4 * (2 * (Real.exp (-t) - 1 + t)) :=
            mul_le_mul he1 h7 (by positivity) (by norm_num)
          linarith [h6, h8]
        linarith [hsq1, hsq2]
      · have hsq1 : (1 - Real.exp (-t)) ^ 2 ≤ 1 := by
          have h : (1 - Real.exp (-t)) ≤ 1 := by linarith [Real.exp_nonneg (-t)]
          have h2 := pow_le_pow_left₀ h1e h 2
          simpa using h2
        have hge : (1 : ℝ) ≤ Real.exp (-t) - 1 + t := by
          linarith [Real.exp_nonneg (-t), ht2.le]
        linarith [hsq1, hge]
    rw [hident]
    linarith [hsq]
  have hI1dbl : ∀ β : ℝ, 0 < β →
      (∫ y in Set.Ioo (-1 : ℝ) 0, (Real.exp ((2 * β) * y) - 1 - (2 * β) * y) ∂ν)
        ≤ 20 * ∫ y in Set.Ioo (-1 : ℝ) 0, (Real.exp (β * y) - 1 - β * y) ∂ν := by
    intro β hβ
    have hle := MeasureTheory.setIntegral_mono_on (hIntI1 (2 * β) (by linarith))
      ((hIntI1 β hβ.le).const_mul 20) measurableSet_Ioo (fun y hy => by
        have hβy : β * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le (le_of_lt hy.2)
        have h2 := hpt (-(β * y)) (by linarith)
        have e1 : Real.exp ((2 * β) * y) = Real.exp (-(2 * (-(β * y)))) := by
          congr 1
          ring
        have e2 : Real.exp (β * y) = Real.exp (- (-(β * y))) := by
          congr 1
          ring
        rw [e1, e2]
        linarith [h2])
    rwa [integral_const_mul] at hle
  have hsplit : ∀ θ : ℝ, 0 < θ →
      (∫ y in Set.Iio (0 : ℝ), (Real.exp (θ * y) - 1 - (if -1 < y then θ * y else 0)) / θ ∂ν)
        = (∫ y in Set.Ioo (-1 : ℝ) 0, (Real.exp (θ * y) - 1 - θ * y) / θ ∂ν)
          + (∫ y in Set.Iic (-1 : ℝ), (Real.exp (θ * y) - 1) / θ ∂ν) :=
    fun θ hθ => Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_unbounded_jump_split_integrable_v2
      ν hμ θ hθ
  have hψhi : ∀ β : ℝ, 0 < β → ψ (2 * β)
      ≤ 2 * a * β + ∫ y in Set.Ioo (-1 : ℝ) 0,
          (Real.exp ((2 * β) * y) - 1 - (2 * β) * y) ∂ν := by
    intro β hβ
    have h := Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_unbounded_triplet_eq
      P D ψ hψ (2 * β) (by linarith)
    rw [hsplit (2 * β) (by linarith)] at h
    have h' : ψ (2 * β) / (2 * β)
        = a + (∫ y in Set.Ioo (-1 : ℝ) 0, (Real.exp ((2 * β) * y) - 1 - (2 * β) * y) / (2 * β) ∂ν)
          + (∫ y in Set.Iic (-1 : ℝ), (Real.exp ((2 * β) * y) - 1) / (2 * β) ∂ν) := by
      rw [h, ← hσdef, ← hadef]
      simp only [hσ0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        add_zero]
      ring
    have hI2 : (∫ y in Set.Iic (-1 : ℝ), (Real.exp ((2 * β) * y) - 1) ∂ν) ≤ 0 := by
      have h := hI2le (2 * β) (by linarith)
      have e : (∫ y in Set.Iic (-1 : ℝ), (Real.exp ((2 * β) * y) - 1) / (2 * β) ∂ν)
          = (∫ y in Set.Iic (-1 : ℝ), (Real.exp ((2 * β) * y) - 1) ∂ν) / (2 * β) := by
        simp only [div_eq_mul_inv, MeasureTheory.integral_mul_const]
      rw [e] at h
      have h2 := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 2 * β by linarith) h
      rwa [mul_div_cancel₀ _ (show (2 : ℝ) * β ≠ 0 by positivity)] at h2
    have h2β : (0 : ℝ) < 2 * β := by linarith
    have e1 : ψ (2 * β) = (2 * β) * (ψ (2 * β) / (2 * β)) := (mul_div_cancel₀ _ h2β.ne').symm
    rw [e1, h']
    have eI1 : (∫ y in Set.Ioo (-1 : ℝ) 0, (Real.exp ((2 * β) * y) - 1 - (2 * β) * y) / (2 * β) ∂ν)
        = (∫ y in Set.Ioo (-1 : ℝ) 0, (Real.exp ((2 * β) * y) - 1 - (2 * β) * y) ∂ν) / (2 * β) := by
      simp only [div_eq_mul_inv, MeasureTheory.integral_mul_const]
    have eI2 : (∫ y in Set.Iic (-1 : ℝ), (Real.exp ((2 * β) * y) - 1) / (2 * β) ∂ν)
        = (∫ y in Set.Iic (-1 : ℝ), (Real.exp ((2 * β) * y) - 1) ∂ν) / (2 * β) := by
      simp only [div_eq_mul_inv, MeasureTheory.integral_mul_const]
    have c1 : (2 * β) * (∫ y in Set.Ioo (-1 : ℝ) 0, (Real.exp ((2 * β) * y) - 1 - (2 * β) * y) / (2 * β) ∂ν)
        = ∫ y in Set.Ioo (-1 : ℝ) 0, (Real.exp ((2 * β) * y) - 1 - (2 * β) * y) ∂ν := by
      rw [eI1]
      exact mul_div_cancel₀ _ h2β.ne'
    have c2 : (2 * β) * (∫ y in Set.Iic (-1 : ℝ), (Real.exp ((2 * β) * y) - 1) / (2 * β) ∂ν)
        = ∫ y in Set.Iic (-1 : ℝ), (Real.exp ((2 * β) * y) - 1) ∂ν := by
      rw [eI2]
      exact mul_div_cancel₀ _ h2β.ne'
    linarith [c1, c2, hI2]
  have hψlo : ∀ β : ℝ, 0 < β → a * β
      + (∫ y in Set.Ioo (-1 : ℝ) 0, (Real.exp (β * y) - 1 - β * y) ∂ν) - M ≤ ψ β := by
    intro β hβ
    have h := Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_unbounded_norm_lower
      P D ψ hψ β hβ
    rw [hMeq] at h
    have e1 : (∫ y in Set.Ioo (-1 : ℝ) 0, (Real.exp (β * y) - 1 - β * y) / β ∂ν)
        = (∫ y in Set.Ioo (-1 : ℝ) 0, (Real.exp (β * y) - 1 - β * y) ∂ν) / β := by
      simp only [div_eq_mul_inv, MeasureTheory.integral_mul_const]
    rw [e1] at h
    have h' : a + (∫ y in Set.Ioo (-1 : ℝ) 0, (Real.exp (β * y) - 1 - β * y) ∂ν) / β - M / β
        ≤ ψ β / β := by
      have h2 := h
      rw [← hσdef, ← hadef] at h2
      simp only [hσ0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        zero_div, add_zero] at h2
      exact h2
    have e2 : ψ β = β * (ψ β / β) := (mul_div_cancel₀ _ hβ.ne').symm
    rw [e2]
    have h3 := mul_le_mul_of_nonneg_left h' hβ.le
    have c1 : β * ((∫ y in Set.Ioo (-1 : ℝ) 0, (Real.exp (β * y) - 1 - β * y) ∂ν) / β)
        = ∫ y in Set.Ioo (-1 : ℝ) 0, (Real.exp (β * y) - 1 - β * y) ∂ν :=
      mul_div_cancel₀ _ hβ.ne'
    have c2 : β * (M / β) = M := mul_div_cancel₀ _ hβ.ne'
    linarith [h3, c1, c2]
  -- ψ doubling, eventually
  have hψdbl : ∀ᶠ β in atTop, ψ (2 * β) ≤ 21 * ψ β ∧ (1 : ℝ) ≤ β
      ∧ 2 * q + 2 ≤ ψ β ∧ 2 * q + 2 ≤ ψ (2 * β) := by
    obtain ⟨β₀, _hβ₀1, hβ₀⟩ :=
      Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_unbounded_superlinear
        P D ψ hψ hNBV (18 * |a| + 20 * M + 1)
    have hψat := Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_exponent_atTop
      Ω P D ψ hψ
    obtain ⟨β₁, hβ₁⟩ := eventually_atTop.1 (tendsto_atTop.1 hψat (2 * q + 2))
    have hψat2 : Tendsto (fun β : ℝ => ψ (2 * β)) atTop atTop :=
      hψat.comp (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
    obtain ⟨β₂, hβ₂⟩ := eventually_atTop.1 (tendsto_atTop.1 hψat2 (2 * q + 2))
    filter_upwards [eventually_ge_atTop (max (max β₀ β₁) (max β₂ 1))] with β hβ
    have h1β : (1 : ℝ) ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ)
    have hβpos : (0 : ℝ) < β := by linarith
    have hsup := hβ₀ β (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ))
    have hbig : 2 * q + 2 ≤ ψ β :=
      hβ₁ β (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβ))
    have hbig2 : 2 * q + 2 ≤ ψ (2 * β) :=
      hβ₂ β (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβ))
    refine ⟨?_, h1β, hbig, hbig2⟩
    have hI1β : (∫ y in Set.Ioo (-1 : ℝ) 0, (Real.exp (β * y) - 1 - β * y) ∂ν)
        ≤ ψ β - a * β + M := by linarith [hψlo β hβpos]
    have hψ2β : ψ (2 * β) ≤ 2 * a * β + 20 * (ψ β - a * β + M) := by
      have h1 := hψhi β hβpos
      have h2 := hI1dbl β hβpos
      linarith [h1, h2, hI1β]
    have hC : (18 * |a| + 20 * M) * β < ψ β := by
      have h := (lt_div_iff₀ hβpos).1 hsup
      linarith
    have hMβ : 20 * M ≤ 20 * M * β := by
      have h1 : (20 : ℝ) * M * 1 ≤ 20 * M * β :=
        mul_le_mul_of_nonneg_left h1β (by linarith [hMnn])
      linarith [h1]
    have hna : -18 * a * β ≤ 18 * |a| * β := by
      have h1 : -a ≤ |a| := neg_le_abs a
      have h2 : (-18 : ℝ) * a ≤ 18 * |a| := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 hβpos.le
      linarith [h3]
    linarith [hψ2β, hC, hMβ, hna]
  -- positivity of the doubling constant
  have hc0 : (0 : ℝ) < 2 / 21 - 4 * Real.exp (-4) := by
    have h1 : Real.exp (-4) < 1 / 50 := by
      have e1 : Real.exp (-4) = (Real.exp (-1)) ^ 4 := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
      have h3 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h4 : Real.exp (-1) < 1 / 2.7 := by
        have e2 : Real.exp (-1) = 1 / Real.exp 1 := by
          rw [Real.exp_neg, one_div]
        rw [e2]
        exact one_div_lt_one_div_of_lt (by norm_num) h3
      have h5 : (Real.exp (-1)) ^ 4 < (1 / 2.7) ^ 4 :=
        pow_lt_pow_left₀ h4 (Real.exp_nonneg _) (by norm_num)
      rw [e1]
      refine lt_trans h5 (by norm_num)
    linarith
  -- final assembly
  rw [hW0]
  simp only [mul_zero, sub_zero]
  refine tendsto_atTop.2 (fun C => ?_)
  obtain ⟨B, hB⟩ := eventually_atTop.1 (tendsto_atTop.1 hRtop
    (max (C / (2 / 21 - 4 * Real.exp (-4))) 0))
  filter_upwards [hψdbl, eventually_ge_atTop B] with β hβ hBβ
  have hψβpos : (0 : ℝ) < ψ β := by linarith [hβ.2.2.1]
  have hψ2pos : (0 : ℝ) < ψ (2 * β) := by linarith [hβ.2.2.2]
  have hψq : (0 : ℝ) < ψ β - q := by linarith [hβ.2.2.1]
  have hψ2q : (0 : ℝ) < ψ (2 * β) - q := by linarith [hβ.2.2.2]
  have hΦnn : (0 : ℝ) ≤ β ^ 2 * (ψ β - q)⁻¹ := le_trans (le_max_right _ _) (hB β hBβ)
  have hCΦ : C ≤ (2 / 21 - 4 * Real.exp (-4)) * (β ^ 2 * (ψ β - q)⁻¹) := by
    by_cases hC : C ≤ 0
    · exact le_trans hC (mul_nonneg hc0.le hΦnn)
    · push_neg at hC
      have h1 : C / (2 / 21 - 4 * Real.exp (-4)) ≤ β ^ 2 * (ψ β - q)⁻¹ :=
        le_trans (le_max_left _ _) (hB β hBβ)
      have h2 := (div_le_iff₀ hc0).1 h1
      linarith [h2]
  have hkey : (2 / 21 - 4 * Real.exp (-4)) * (β ^ 2 * (ψ β - q)⁻¹)
      ≤ (2 * β) ^ 2 * (ψ (2 * β) - q)⁻¹
        - 4 * Real.exp (-4) * (β ^ 2 * (ψ β - q)⁻¹) := by
    have s1 : (ψ (2 * β))⁻¹ ≤ (ψ (2 * β) - q)⁻¹ := by
      have h := one_div_le_one_div_of_le hψ2q (by linarith : ψ (2 * β) - q ≤ ψ (2 * β))
      rwa [one_div, one_div] at h
    have s2 : (21 * ψ β)⁻¹ ≤ (ψ (2 * β))⁻¹ := by
      have h := one_div_le_one_div_of_le hψ2pos hβ.1
      rwa [one_div, one_div] at h
    have s3 : (42 * (ψ β - q))⁻¹ ≤ (21 * ψ β)⁻¹ := by
      have h := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < 21 * ψ β)
        (by linarith : 21 * ψ β ≤ 42 * (ψ β - q))
      rwa [one_div, one_div] at h
    have s4 : (2 / 21) * (β ^ 2 * (ψ β - q)⁻¹) ≤ (2 * β) ^ 2 * (ψ (2 * β) - q)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left (le_trans s3 (le_trans s2 s1))
        (by positivity : (0 : ℝ) ≤ (2 * β) ^ 2)
      have e : (2 * β) ^ 2 * (42 * (ψ β - q))⁻¹ = (2 / 21) * (β ^ 2 * (ψ β - q)⁻¹) := by
        field_simp [hψq.ne']
        ring
      linarith [hmul, e]
    linarith [s4]
  linarith [hkey, hCΦ]
