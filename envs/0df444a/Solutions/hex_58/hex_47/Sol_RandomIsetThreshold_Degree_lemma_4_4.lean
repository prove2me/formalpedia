-- Prove2me | solution 1 for RandomIsetThreshold.Degree.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:08:38.399445+00:00
-- url     : https://prove2.me/submissions/d00ff255-5452-42bf-9f70-e6fe5d40c8ee

import Mathlib
import Definitions.hex_94.hex_58.Def_RandomIsetThreshold_Degree_ResamplingPath
import Theorems.hex_b8.hex_fe.Thm_RandomIsetThreshold_Degree_claim_A_3

open MeasureTheory
open scoped ENNReal BigOperators
universe u_lemma_4_4

namespace RandomIsetThreshold.Degree
namespace L44aux

variable {n r : ℕ}

lemma measurable_W {Ω : Type*} [MeasurableSpace Ω] (f : Cube n r → Ω → Vector n)
    (hf : SeedMeasurable f) :
    Measurable (fun w : ((Cube n r × Cube n r) × Cube n r) × Ω =>
      ENNReal.ofReal (sqDist (f w.1.1.1 w.2) (f (resample w.1.1.1 w.1.1.2 w.1.2) w.2))) := by
  refine measurable_from_prod_countable_right (fun x => ?_)
  have h1 := hf x.1.1
  have h2 := hf (resample x.1.1 x.1.2 x.2)
  refine ENNReal.measurable_ofReal.comp ?_
  unfold sqDist
  refine Finset.measurable_sum _ (fun v _ => ?_)
  exact (((measurable_pi_apply v).comp h1).sub ((measurable_pi_apply v).comp h2)).pow_const 2

lemma path_ns_eq {Ω : Type*} [MeasurableSpace Ω] (p τ : unitInterval) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Cube n r → Ω → Vector n) (hf : SeedMeasurable f) :
    ∫⁻ z, ENNReal.ofReal (sqDist (f (pathGraph z.1 0) z.2) (f (pathGraph z.1 1) z.2))
        ∂((pathLaw n r p τ).prod μ) = noiseSensitivity p τ μ f := by
  set W := fun w : ((Cube n r × Cube n r) × Cube n r) × Ω =>
      ENNReal.ofReal (sqDist (f w.1.1.1 w.2) (f (resample w.1.1.1 w.1.1.2 w.1.2) w.2)) with hWdef
  have hW : Measurable W := measurable_W f hf
  set φ : PathSample n r → (Cube n r × Cube n r) × Cube n r :=
    fun x => ((x.1 0, x.1 1), x.2 1) with hφ
  have hφm : Measurable φ := by
    refine Measurable.prodMk (Measurable.prodMk ?_ ?_) ?_
    · exact (measurable_pi_apply 0).comp measurable_fst
    · exact (measurable_pi_apply 1).comp measurable_fst
    · exact (measurable_pi_apply 1).comp measurable_snd
  have hint : (fun z : PathSample n r × Ω =>
      ENNReal.ofReal (sqDist (f (pathGraph z.1 0) z.2) (f (pathGraph z.1 1) z.2))) =
      W ∘ Prod.map φ id := by
    funext z; rfl
  have hlaw : (pathLaw n r p τ).map φ =
      ((graphLaw n r p).prod (graphLaw n r p)).prod (graphLaw n r τ) := by
    have h1 : φ = Prod.map (fun a : ℕ → Cube n r => (a 0, a 1)) (fun b : ℕ → Cube n r => b 1) := rfl
    rw [h1, pathLaw, ← Measure.map_prod_map]
    · rw [Measure.infinitePi_map_eval_prod (by norm_num : (0 : ℕ) ≠ 1),
        Measure.infinitePi_map_eval]
    · exact Measurable.prodMk (measurable_pi_apply 0) (measurable_pi_apply 1)
    · exact measurable_pi_apply 1
  have hlaw2 : ((pathLaw n r p τ).prod μ).map (Prod.map φ id) =
      (((graphLaw n r p).prod (graphLaw n r p)).prod (graphLaw n r τ)).prod μ := by
    rw [← Measure.map_prod_map _ _ hφm measurable_id, hlaw, Measure.map_id]
  rw [hint]
  change ∫⁻ a, W (Prod.map φ id a) ∂((pathLaw n r p τ).prod μ) = _
  rw [← lintegral_map hW (hφm.prodMap measurable_id), hlaw2,
    lintegral_prod _ hW.aemeasurable]
  rw [lintegral_prod _ (measurable_of_countable _).aemeasurable]
  rw [lintegral_prod _ (measurable_of_countable _).aemeasurable]
  unfold noiseSensitivity
  simp only [hWdef]

end L44aux
end RandomIsetThreshold.Degree

open RandomIsetThreshold.Degree in
theorem solution
(n r : ℕ) (hr : 2 ≤ r) (hn : 4 ≤ n) (p : unitInterval)
    (ε κ : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (hκ : 0 < κ ∧ κ < 1 / Real.exp 1)
    (ξ : ℝ) (hξ : 0 < ξ ∧ ξ ≤ 1 / 2)
    (hreg : Regime n r p (Real.exp 1) ξ)
    (hτ : noiseRate n r p κ ≤ 1 / 2)
    {Ω : Type u_lemma_4_4} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Cube n r → Ω → Vector n) (hf : SeedMeasurable f)
    (hnoise : ∃ τ₀ : unitInterval,
      Real.sqrt κ / ((p : ℝ) * scale n r p ^ r) ≤ (τ₀ : ℝ) ∧
        noiseSensitivity p τ₀ μ f ≤ ENNReal.ofReal (κ * scale n r p)) :
    sectionProbability (n := n) (r := r) p κ μ (eventS01 p ε f)ᶜ ≤
      200 ^ 2 / ε * Real.sqrt κ * Real.log (1 / κ) := by
  -- basic positivity facts
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnr : (0 : ℝ) < (n : ℝ) ^ (r - 1) := pow_pos hn0 _
  have he : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith
  have hnp : Real.exp 1 ≤ (n : ℝ) ^ (r - 1) * (p : ℝ) := by
    have h := hreg.1
    rw [div_le_iff₀ hnr] at h
    linarith
  have hp0 : 0 < (p : ℝ) := by
    by_contra h
    push Not at h
    have : (n : ℝ) ^ (r - 1) * (p : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnr.le h
    linarith
  have hp1 : (p : ℝ) < 1 := by
    have h := hreg.2
    have : 0 < Real.rpow (n : ℝ) (-ξ) := Real.rpow_pos_of_pos hn0 _
    linarith
  have hlog1 : 0 < Real.log ((n : ℝ) ^ (r - 1) * (p : ℝ)) := Real.log_pos (by linarith)
  have hlog2 : 0 < -Real.log (1 - (p : ℝ)) := by
    have := Real.log_neg (by linarith : (0 : ℝ) < 1 - p) (by linarith)
    linarith
  have hL : 0 < scale n r p := by
    unfold scale
    apply Real.rpow_pos_of_pos
    apply div_pos _ hlog2
    exact mul_pos (by exact_mod_cast Nat.factorial_pos _) hlog1
  set L := scale n r p with hLdef
  have hpL : 0 < (p : ℝ) * L ^ r := mul_pos hp0 (pow_pos hL r)
  -- κ facts
  have hκ1 : κ < 1 := by
    have : 1 / Real.exp 1 < 1 := by rw [div_lt_one (by positivity)]; exact he
    linarith [hκ.2]
  have hlogκ : 1 < Real.log (1 / κ) := by
    rw [Real.lt_log_iff_exp_lt (by have := hκ.1; positivity)]
    have h := hκ.2
    rw [lt_div_iff₀ (by positivity)] at h
    rw [lt_div_iff₀ hκ.1]
    linarith [mul_comm κ (Real.exp 1)]
  have hsκ0 : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ.1
  have hsκ1 : Real.sqrt κ < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hκ1
  -- the rate
  set τ := rateParameter n r p κ with hτdef
  have hrate : 0 < noiseRate n r p κ := by
    unfold noiseRate; exact div_pos (by linarith) hpL
  have hτval : (τ : ℝ) = noiseRate n r p κ := by
    simp only [hτdef, rateParameter]
    rw [min_eq_right (by linarith), max_eq_right hrate.le]
  obtain ⟨τ₀, hτ₀, hNS₀⟩ := hnoise
  have hτ₀pos : 0 < (τ₀ : ℝ) := lt_of_lt_of_le (div_pos hsκ0 hpL) hτ₀
  have hτpos : 0 < (τ : ℝ) := hτval ▸ hrate
  have hA3 := claim_A_3 n r hr p τ τ₀ ⟨hp0, hp1⟩ hτpos hτ₀pos μ f hf
  set B := Real.log (1 / κ) / Real.sqrt κ with hB
  have hmax : max ((τ : ℝ) / τ₀) 1 ≤ B := by
    apply max_le
    · rw [hτval]
      unfold noiseRate
      calc Real.log (1 / κ) / ((p : ℝ) * scale n r p ^ r) / τ₀
          ≤ Real.log (1 / κ) / ((p : ℝ) * scale n r p ^ r) /
              (Real.sqrt κ / ((p : ℝ) * scale n r p ^ r)) := by
            apply div_le_div_of_nonneg_left (div_pos (by linarith) hpL).le
              (div_pos hsκ0 hpL) hτ₀
        _ = B := by
            have hs : scale n r p ^ r ≠ 0 := (pow_pos hL r).ne'
            rw [hB]; field_simp
    · rw [hB, le_div_iff₀ hsκ0]; linarith
  have hNS : noiseSensitivity p τ μ f ≤
      ENNReal.ofReal (Real.sqrt κ * Real.log (1 / κ) * L) := by
    refine hA3.trans ?_
    calc ENNReal.ofReal (max ((τ : ℝ) / τ₀) 1) * noiseSensitivity p τ₀ μ f
        ≤ ENNReal.ofReal B * ENNReal.ofReal (κ * L) := by
          gcongr
      _ = ENNReal.ofReal (B * (κ * L)) := by
          rw [← ENNReal.ofReal_mul (by rw [hB]; positivity)]
      _ = ENNReal.ofReal (Real.sqrt κ * Real.log (1 / κ) * L) := by
          congr 1
          rw [hB]
          have hk : κ = Real.sqrt κ * Real.sqrt κ := (Real.mul_self_sqrt hκ.1.le).symm
          field_simp
          nth_rewrite 1 [hk]
          ring
  -- the path expectation equals the noise sensitivity
  have : IsProbabilityMeasure (ensembleLaw n r p κ) := by
    unfold ensembleLaw; infer_instance
  set ν := (ensembleLaw n r p κ).prod μ with hν
  set X : PathSample n r × Ω → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (sqDist (f (pathGraph z.1 0) z.2) (f (pathGraph z.1 1) z.2)) with hX
  have hEX : ∫⁻ z, X z ∂ν = noiseSensitivity p τ μ f := by
    rw [hν, hX]
    exact L44aux.path_ns_eq p τ μ f hf
  have hXm : Measurable X := by
    have hφm : Measurable (fun z : PathSample n r × Ω =>
        (((z.1.1 0, z.1.1 1), z.1.2 1), z.2)) := by
      refine Measurable.prodMk (Measurable.prodMk (Measurable.prodMk ?_ ?_) ?_) measurable_snd
      · exact (measurable_pi_apply 0).comp (measurable_fst.comp measurable_fst)
      · exact (measurable_pi_apply 1).comp (measurable_fst.comp measurable_fst)
      · exact (measurable_pi_apply 1).comp (measurable_snd.comp measurable_fst)
    have hXeq : X = (fun w : ((Cube n r × Cube n r) × Cube n r) × Ω =>
        ENNReal.ofReal (sqDist (f w.1.1.1 w.2) (f (resample w.1.1.1 w.1.1.2 w.1.2) w.2))) ∘
        (fun z : PathSample n r × Ω => (((z.1.1 0, z.1.1 1), z.1.2 1), z.2)) := by
      funext z; rfl
    rw [hXeq]
    exact (L44aux.measurable_W f hf).comp hφm
  -- stability coefficient
  set α := stabilityCoefficient ε with hα
  have hαval : α = 1 / 2 - Real.sqrt (12 / 49) := by
    rw [hα, stabilityCoefficient, tolerance]
    have hε0 : ε ≠ 0 := hε.1.ne'
    have : 12 * (ε / 49) / ε = 12 / 49 := by field_simp
    rw [this]
  have hαlb : 1 / 200 ≤ α := by
    rw [hαval]
    have : Real.sqrt (12 / 49) ≤ 99 / 200 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hεL : 0 < ε * L := mul_pos hε.1 hL
  set c := α ^ 2 * (ε * L) with hc
  have hc0 : 0 < c := by
    have : 0 < α := by linarith
    positivity
  have hsub : (eventS01 (n := n) (r := r) (Ω := Ω) p ε f)ᶜ ⊆ {z | ENNReal.ofReal c ≤ X z} := by
    intro z hz
    simp only [eventS01, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hz
    simp only [Set.mem_setOf_eq, hX]
    apply ENNReal.ofReal_le_ofReal
    have hα0 : 0 ≤ α * Real.sqrt (ε * L) := by
      have : 0 < α := by linarith
      positivity
    have := (Real.lt_sqrt hα0).mp hz
    rw [mul_pow, Real.sq_sqrt hεL.le] at this
    rw [hc]; linarith
  have hmk := mul_meas_ge_le_lintegral₀ hXm.aemeasurable (ENNReal.ofReal c) (μ := ν)
  rw [hEX] at hmk
  have hmeas : ν (eventS01 (n := n) (r := r) (Ω := Ω) p ε f)ᶜ ≤
      ENNReal.ofReal (Real.sqrt κ * Real.log (1 / κ) * L / c) := by
    refine (measure_mono hsub).trans ?_
    rw [ENNReal.ofReal_div_of_pos hc0, ENNReal.le_div_iff_mul_le (Or.inl (by simp [hc0]))
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmk.trans hNS
  have hfinal : Real.sqrt κ * Real.log (1 / κ) * L / c ≤
      200 ^ 2 / ε * Real.sqrt κ * Real.log (1 / κ) := by
    rw [hc, div_le_iff₀ (by positivity)]
    have hα2 : (1 / 200 : ℝ) ^ 2 ≤ α ^ 2 := by
      apply pow_le_pow_left₀ (by norm_num) hαlb
    have hpos : 0 < Real.sqrt κ * Real.log (1 / κ) * L := by
      have : 0 < Real.log (1 / κ) := by linarith
      positivity
    have : 200 ^ 2 / ε * Real.sqrt κ * Real.log (1 / κ) * (α ^ 2 * (ε * L)) =
        (200 ^ 2 * α ^ 2) * (Real.sqrt κ * Real.log (1 / κ) * L) := by
      have hε0 : ε ≠ 0 := hε.1.ne'
      field_simp
    rw [this]
    have h1 : 1 ≤ 200 ^ 2 * α ^ 2 := by nlinarith
    nlinarith
  unfold sectionProbability
  rw [← hν]
  have hl0 : 0 < Real.log (1 / κ) := by linarith
  have hε0' : 0 < ε := hε.1
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (hmeas.trans (ENNReal.ofReal_le_ofReal hfinal))
