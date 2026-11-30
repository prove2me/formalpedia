-- Prove2me | solution 1 for OTSensitivity.MaxFun.Supplement.limit_infinity
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:13:06.69873+00:00
-- url     : https://prove2.me/submissions/5b8f15a3-9df2-43fb-970f-a456fcbd26b5

import Mathlib
import Definitions.hex_75.hex_a7.Def_RWPI_SqrtLasso_transportCost
import Definitions.hex_99.hex_d2.Def_OTSensitivity_MaxFun_Setting
import Definitions.hex_7c.hex_40.Def_OTSensitivity_MaxFun_Supplement_Entropic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

open OTSensitivity
open OTSensitivity.MaxFun
open OTSensitivity.MaxFun.Supplement

/-- Proof of Theorem 19, p. 38: as `ε → ∞`, `K_ε(ν, ν') → 𝒦(ν × ν') = ∫∫ k(y, y') dν(y) dν'(y')`
in `[0, +∞]`, for all probability measures `ν, ν'` on `𝒴`. -/
theorem solution {𝒴 : Type*} [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴]
    [BorelSpace 𝒴] (k : 𝒴 → 𝒴 → ℝ≥0∞) (hk : OTSensitivity.MaxFun.IsCost k)
    (ν : Measure 𝒴) [IsProbabilityMeasure ν] (ν' : Measure 𝒴) [IsProbabilityMeasure ν'] :
    Tendsto (fun ε : ℝ≥0 => entropicTransportCost k ε ν ν') atTop
      (𝓝 (∫⁻ y, ∫⁻ y', k y y' ∂ν' ∂ν)) := by
        have hkm : Measurable (Function.uncurry k) := hk.1.measurable
        set μ : Measure (𝒴 × 𝒴) := ν.prod ν' with hμ
        have hJ : ∫⁻ y, ∫⁻ y', k y y' ∂ν' ∂ν = ∫⁻ w, Function.uncurry k w ∂μ := by
          rw [hμ, lintegral_prod _ hkm.aemeasurable]
          rfl
        rw [hJ]
        -- upper bound
        have hub : ∀ ε : ℝ≥0, entropicTransportCost k ε ν ν' ≤ ∫⁻ w, Function.uncurry k w ∂μ := by
          intro ε
          unfold entropicTransportCost
          refine (iInf₂_le μ ⟨inferInstance, ?_, ?_⟩).trans ?_
          rotate_left
          · simp [hμ]
          · simp [hμ]
          · rw [← hμ, InformationTheory.klDiv_self, mul_zero, add_zero]
            exact le_rfl
        -- pointwise inequality
        have hkl : ∀ a t : ℝ, 0 < a → 0 ≤ t → 1 ≤ t + a + a⁻¹ * InformationTheory.klFun t := by
          intro a t ha ht
          have h1 : 1 - Real.exp (-a) - a * t ≤ InformationTheory.klFun t := by
            rw [InformationTheory.klFun_apply]
            rcases ht.eq_or_lt with h0 | h0
            · subst h0
              have := Real.exp_pos (-a)
              simp
              positivity
            · have h2 := Real.add_one_le_exp (-a - Real.log t)
              rw [Real.exp_sub, Real.exp_log h0, le_div_iff₀ h0] at h2
              nlinarith
          have h3 : Real.exp (-a) ≤ 1 - a + a ^ 2 := by
            rw [Real.exp_neg]
            have h4 := Real.add_one_le_exp a
            have h5 : (Real.exp a)⁻¹ ≤ (a + 1)⁻¹ := inv_anti₀ (by positivity) h4
            refine h5.trans ?_
            rw [inv_le_iff_one_le_mul₀ (by positivity)]
            nlinarith [pow_pos ha 3]
          have h6 : a * (1 - t - a) ≤ InformationTheory.klFun t := by nlinarith
          have h7 : 1 - t - a ≤ a⁻¹ * InformationTheory.klFun t := by
            rw [inv_mul_eq_div, le_div_iff₀ ha]; linarith
          linarith
        -- key lower bound
        have hlb : ∀ (n : ℕ) (a : ℝ≥0), 0 < a → ∀ ε : ℝ≥0, n * a⁻¹ ≤ ε →
            ∫⁻ w, min (Function.uncurry k w) n ∂μ ≤ n * a + entropicTransportCost k ε ν ν' := by
          intro n a ha ε hε
          unfold entropicTransportCost
          simp only [ENNReal.add_iInf]
          refine le_iInf₂ ?_
          rintro π ⟨hπ, -, -⟩
          by_cases hac : π ≪ μ
          swap
          · rw [InformationTheory.klDiv_of_not_ac hac]
            have hε0 : (ε : ℝ≥0∞) ≠ 0 ∨ n = 0 := by
              by_cases hn : n = 0
              · exact Or.inr hn
              · left
                have : 0 < (n : ℝ≥0) * a⁻¹ := by positivity
                exact ENNReal.coe_ne_zero.2 (this.trans_le hε).ne'
            rcases hε0 with h | h
            · rw [ENNReal.mul_top h]; simp
            · subst h; simp
          have hfm : Measurable (fun w => min (Function.uncurry k w) (n : ℝ≥0∞)) :=
            hkm.min measurable_const
          set F : 𝒴 × 𝒴 → ℝ≥0∞ := fun w => min (Function.uncurry k w) (n : ℝ≥0∞) with hF
          set G : 𝒴 × 𝒴 → ℝ≥0∞ := fun w =>
            ENNReal.ofReal (InformationTheory.klFun (π.rnDeriv μ w).toReal) with hG
          have hGm : Measurable G := by
            apply Measurable.ennreal_ofReal
            exact InformationTheory.measurable_klFun.comp (Measure.measurable_rnDeriv π μ).ennreal_toReal
          have hKL : InformationTheory.klDiv π μ = ∫⁻ w, G w ∂μ :=
            InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac
          have hFg : ∫⁻ w, π.rnDeriv μ w * F w ∂μ = ∫⁻ w, F w ∂π :=
            lintegral_rnDeriv_mul hac hfm.aemeasurable
          have hpt : ∀ᵐ w ∂μ, F w ≤ π.rnDeriv μ w * F w + (n * a + (n * (a⁻¹ : ℝ≥0)) * G w) := by
            filter_upwards [Measure.rnDeriv_ne_top π μ] with w hw
            have h1 : (1 : ℝ≥0∞) ≤ π.rnDeriv μ w + (a + (a⁻¹ : ℝ≥0) * G w) := by
              have h := hkl a (π.rnDeriv μ w).toReal (by exact_mod_cast ha) ENNReal.toReal_nonneg
              have h' := ENNReal.ofReal_le_ofReal h
              have hkn := InformationTheory.klFun_nonneg (ENNReal.toReal_nonneg (a := π.rnDeriv μ w))
              have ha0 : (0 : ℝ) ≤ (a : ℝ)⁻¹ := by positivity
              rw [ENNReal.ofReal_one, ENNReal.ofReal_add (by positivity) (mul_nonneg ha0 hkn),
                ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_toReal hw,
                ENNReal.ofReal_mul ha0, ENNReal.ofReal_coe_nnreal, ← NNReal.coe_inv,
                ENNReal.ofReal_coe_nnreal, add_assoc] at h'
              exact h'
            have hFn : F w ≤ n := min_le_right _ _
            calc F w = 1 * F w := (one_mul _).symm
              _ ≤ (π.rnDeriv μ w + (a + (a⁻¹ : ℝ≥0) * G w)) * F w := by gcongr
              _ = π.rnDeriv μ w * F w + (a + (a⁻¹ : ℝ≥0) * G w) * F w := by rw [add_mul]
              _ ≤ π.rnDeriv μ w * F w + (a + (a⁻¹ : ℝ≥0) * G w) * n := by gcongr
              _ = _ := by ring
          calc ∫⁻ w, F w ∂μ
              ≤ ∫⁻ w, (π.rnDeriv μ w * F w + (n * a + (n * (a⁻¹ : ℝ≥0)) * G w)) ∂μ :=
                lintegral_mono_ae hpt
            _ = ∫⁻ w, F w ∂π + (n * a + (n * (a⁻¹ : ℝ≥0)) * InformationTheory.klDiv π μ) := by
                have hm1 : Measurable (fun w => π.rnDeriv μ w * F w) :=
                  (Measure.measurable_rnDeriv π μ).mul hfm
                rw [lintegral_add_left hm1, hFg,
                  lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                  lintegral_const_mul _ hGm, hKL]
            _ ≤ ∫⁻ w, k w.1 w.2 ∂π + (n * a + ε * InformationTheory.klDiv π μ) := by
                gcongr
                · exact min_le_left _ _
                · exact_mod_cast hε
            _ = _ := by ring
        -- monotone convergence
        have hmc : ⨆ n : ℕ, ∫⁻ w, min (Function.uncurry k w) n ∂μ = ∫⁻ w, Function.uncurry k w ∂μ := by
          rw [← lintegral_iSup (fun n => hkm.min measurable_const)]
          · refine lintegral_congr fun w => ?_
            have : ⨆ n : ℕ, min (Function.uncurry k w) (n : ℝ≥0∞)
                = Function.uncurry k w ⊓ ⨆ n : ℕ, (n : ℝ≥0∞) := (inf_iSup_eq _ _).symm
            rw [this, ENNReal.iSup_natCast, inf_top_eq]
          · intro m n hmn w
            dsimp only
            gcongr
        refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun ε => (hub ε).trans_lt hb⟩
        rw [← hmc, lt_iSup_iff] at hb
        obtain ⟨n, hn⟩ := hb
        obtain ⟨r, hr, hbr⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hn
        have ha : 0 < r / (n + 1) := by positivity
        filter_upwards [eventually_ge_atTop ((n : ℝ≥0) * (r / (n + 1))⁻¹)] with ε hε
        have h := hbr.trans_le (hlb n (r / (n + 1)) ha ε hε)
        have hna : (n : ℝ≥0∞) * ((r / (n + 1) : ℝ≥0) : ℝ≥0∞) ≤ r := by
          have : (n : ℝ≥0) * (r / (n + 1)) ≤ r := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
            gcongr
            simp
          exact_mod_cast this
        have h2 : b + r < entropicTransportCost k ε ν ν' + r := by
          refine h.trans_le ?_
          rw [add_comm]
          gcongr
        exact lt_of_add_lt_add_right h2
