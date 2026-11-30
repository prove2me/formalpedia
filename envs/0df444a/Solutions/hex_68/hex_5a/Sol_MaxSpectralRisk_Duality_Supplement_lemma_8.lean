-- Prove2me | solution 1 for MaxSpectralRisk.Duality.Supplement.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:18:14.891802+00:00
-- url     : https://prove2.me/submissions/a8073ab2-1adc-4eba-a7bf-33ef8e047a06

import Mathlib
import Definitions.hex_ac.hex_dd.Def_MaxSpectralRisk_Duality_Supplement_Correspondence
import Definitions.hex_ac.hex_7d.Def_MaxSpectralRisk_Duality_Supplement_Envelope

open MaxSpectralRisk
open MaxSpectralRisk.Duality
open MaxSpectralRisk.Duality.Supplement

open MeasureTheory Filter Topology

/-- Lemma 8, p. 17: a bounded continuous version of the density gives
approximants in every envelope of the converging sequence, not just eventually. -/
theorem solution {W : Type*} [TopologicalSpace W] [PolishSpace W]
    [MeasurableSpace W] [BorelSpace W]
    (α : ℝ) (hα : 0 < α ∧ α < 1)
    (πs : ℕ → ProbabilityMeasure W) (π Θ : ProbabilityMeasure W)
    (hπ : Tendsto πs atTop (𝓝 π)) (hΘ : Θ ∈ Galpha α π)
    (hη : ∃ η : BoundedContinuousFunction W ℝ, ∀ᵐ w ∂(π : Measure W),
      0 ≤ η w ∧ ENNReal.ofReal (η w) = (Θ : Measure W).rnDeriv (π : Measure W) w) :
    ∃ Θs : ℕ → ProbabilityMeasure W, (∀ k, Θs k ∈ Galpha α (πs k)) ∧
      Tendsto Θs atTop (𝓝 Θ) := by
        obtain ⟨η, hη⟩ := hη
        set c : ℝ := (1 - α)⁻¹ with hc_def
        have hc1 : 1 < c := by
          rw [hc_def]; exact one_lt_inv₀ (by linarith) |>.2 (by linarith)
        have hc0 : 0 ≤ c := by linarith
        have hΘle : (Θ : Measure W) ≤ ENNReal.ofReal c • (π : Measure W) := hΘ
        have hac : (Θ : Measure W) ≪ (π : Measure W) := Measure.absolutelyContinuous_of_le_smul hΘle
        have hρc : (Θ : Measure W).rnDeriv (π : Measure W) ≤ᵐ[(π : Measure W)]
            fun _ => ENNReal.ofReal c := by
          refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) ?_
          intro s hs _
          rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
          have := Measure.le_iff.1 hΘle s hs
          rw [Measure.smul_apply, smul_eq_mul] at this
          exact this
        let η' : BoundedContinuousFunction W ℝ := (η ⊓ BoundedContinuousFunction.const W c) ⊔ 0
        have hη'v : ∀ w, η' w = max (min (η w) c) 0 := fun w => rfl
        have hη'0 : ∀ w, 0 ≤ η' w := fun w => by rw [hη'v]; exact le_max_right _ _
        have hη'c : ∀ w, η' w ≤ c := fun w => by
          rw [hη'v]; exact max_le (min_le_right _ _) hc0
        have hη'meas : Measurable (fun w => η' w) := η'.continuous.measurable
        have hae : ∀ᵐ w ∂(π : Measure W),
            (Θ : Measure W).rnDeriv (π : Measure W) w = ((Real.toNNReal (η' w) : NNReal) : ENNReal) := by
          filter_upwards [hη, hρc] with w h1 h2
          obtain ⟨h0, he⟩ := h1
          rw [← he] at h2
          have hle : η w ≤ c := (ENNReal.ofReal_le_ofReal_iff hc0).1 h2
          have : η' w = η w := by rw [hη'v, min_eq_left hle, max_eq_left h0]
          rw [← he, this]; rfl
        have hΘeq : (Θ : Measure W) = (π : Measure W).withDensity
            (fun w => ((Real.toNNReal (η' w) : NNReal) : ENNReal)) := by
          rw [← withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq _ _ hac]
        have hΘint : ∀ g : W → ℝ, ∫ w, g w ∂(Θ : Measure W) = ∫ w, η' w * g w ∂(π : Measure W) := by
          intro g
          rw [hΘeq, integral_withDensity_eq_integral_smul hη'meas.real_toNNReal]
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hη'0 w)]
        have hm1 : ∫ w, η' w ∂(π : Measure W) = 1 := by
          have := hΘint (fun _ => 1)
          simp only [mul_one] at this
          rw [← this]; simp

        have hπ' := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).1 hπ
        let m : ℕ → ℝ := fun k => ∫ w, η' w ∂(πs k : Measure W)
        let s : ℕ → ℝ := fun k => (c - 1) / (c - 1 + c * |m k - 1|)
        have hD : ∀ k, 0 < c - 1 + c * |m k - 1| := fun k => by
          have := abs_nonneg (m k - 1); nlinarith
        have hsD : ∀ k, s k * (c - 1 + c * |m k - 1|) = c - 1 := fun k =>
          div_mul_cancel₀ _ (hD k).ne'
        have hs0 : ∀ k, 0 ≤ s k := fun k => div_nonneg (by linarith) (hD k).le
        have hsup : ∀ k, s k * (c - m k) ≤ c - 1 := fun k => by
          rw [← hsD k]
          refine mul_le_mul_of_nonneg_left ?_ (hs0 k)
          have h1 := neg_abs_le (m k - 1)
          have h2 := abs_nonneg (m k - 1)
          nlinarith
        have hslow : ∀ k, s k * m k ≤ 1 := fun k => by
          have h1 := le_abs_self (m k - 1)
          have h2 := abs_nonneg (m k - 1)
          have h3 := hsD k
          have h4 := hs0 k
          have hs1 : s k ≤ 1 := by nlinarith [mul_nonneg h4 h2]
          nlinarith [mul_nonneg h4 (sub_nonneg.2 h1), mul_nonneg h4 h2]
        let g : ℕ → W → ℝ := fun k w => 1 + s k * (η' w - m k)
        have hg0 : ∀ k w, 0 ≤ g k w := fun k w => by
          have := mul_nonneg (hs0 k) (hη'0 w)
          have := hslow k
          show 0 ≤ 1 + s k * (η' w - m k)
          nlinarith
        have hgc : ∀ k w, g k w ≤ c := fun k w => by
          have := mul_le_mul_of_nonneg_left (hη'c w) (hs0 k)
          have := hsup k
          show 1 + s k * (η' w - m k) ≤ c
          nlinarith
        have hgmeas : ∀ k, Measurable (g k) := fun k =>
          measurable_const.add (measurable_const.mul (hη'meas.sub measurable_const))
        have hgint : ∀ k (f : W → ℝ), Integrable f (πs k : Measure W) →
            ∫ w, g k w * f w ∂(πs k : Measure W) = ∫ w, f w ∂(πs k : Measure W)
              + s k * (∫ w, η' w * f w ∂(πs k : Measure W) - m k * ∫ w, f w ∂(πs k : Measure W)) := by
          intro k f hf
          have hηf : Integrable (fun w => η' w * f w) (πs k : Measure W) := by
            refine hf.bdd_mul (c := c) η'.continuous.aestronglyMeasurable ?_
            exact Eventually.of_forall fun w => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hη'0 w)]; exact hη'c w
          have : (fun w => g k w * f w) = fun w => f w + s k * (η' w * f w - m k * f w) := by
            funext w; show (1 + s k * (η' w - m k)) * f w = _; ring
          rw [this, integral_add hf, integral_const_mul, integral_sub hηf, integral_const_mul]
          · exact hf.const_mul _
          · exact (hηf.sub (hf.const_mul _)).const_mul _
        have hg1 : ∀ k, ∫ w, g k w ∂(πs k : Measure W) = 1 := fun k => by
          have := hgint k (fun _ => 1) (integrable_const _)
          simp only [mul_one] at this
          rw [this]; simp
          exact Or.inr (sub_self _)
        let Θs : ℕ → ProbabilityMeasure W := fun k =>
          ⟨(πs k : Measure W).withDensity (fun w => ((Real.toNNReal (g k w) : NNReal) : ENNReal)), by
            constructor
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
            have h := ofReal_integral_eq_lintegral_ofReal (μ := (πs k : Measure W)) (f := g k)
              ?_ (Eventually.of_forall fun w => hg0 k w)
            · rw [hg1 k, ENNReal.ofReal_one] at h
              exact h.symm
            · refine Integrable.of_bound (C := c) (hgmeas k).aestronglyMeasurable
                (Eventually.of_forall fun w => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (hg0 k w)]; exact hgc k w⟩
        refine ⟨Θs, fun k => ?_, ?_⟩
        · show (πs k : Measure W).withDensity (fun w => ((Real.toNNReal (g k w) : NNReal) : ENNReal))
            ≤ ENNReal.ofReal c • (πs k : Measure W)
          refine Measure.le_iff.2 fun t ht => ?_
          rw [withDensity_apply _ ht, Measure.smul_apply, smul_eq_mul, ← setLIntegral_const]
          refine setLIntegral_mono measurable_const fun w _ => ?_
          exact ENNReal.ofReal_le_ofReal (hgc k w)
        · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
          intro f
          have hF := hπ' f
          have hEF := hπ' (η' * f)
          have hM := hπ' η'
          simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply] at hEF
          rw [hm1] at hM
          have hS : Tendsto s atTop (𝓝 1) := by
            have : Tendsto s atTop (𝓝 ((c - 1) / (c - 1 + c * |1 - 1|))) := by
              refine tendsto_const_nhds.div (tendsto_const_nhds.add
                (tendsto_const_nhds.mul ((hM.sub_const 1).abs))) ?_
              simp; linarith
            simpa [show c - 1 ≠ 0 by linarith] using this
          have hlim := hF.add (hS.mul (hEF.sub (hM.mul hF)))
          have heq : ∀ k, ∫ w, f w ∂(Θs k : Measure W) = ∫ w, f w ∂(πs k : Measure W)
              + s k * (∫ w, η' w * f w ∂(πs k : Measure W) - m k * ∫ w, f w ∂(πs k : Measure W)) := by
            intro k
            show ∫ w, f w ∂((πs k : Measure W).withDensity
              (fun w => ((Real.toNNReal (g k w) : NNReal) : ENNReal))) = _
            rw [integral_withDensity_eq_integral_smul (hgmeas k).real_toNNReal, ← hgint k f
              (f.integrable _)]
            refine integral_congr_ae (Eventually.of_forall fun w => ?_)
            simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hg0 k w)]
          rw [hΘint]
          refine (tendsto_congr heq).2 ?_
          convert hlim using 2
          ring
