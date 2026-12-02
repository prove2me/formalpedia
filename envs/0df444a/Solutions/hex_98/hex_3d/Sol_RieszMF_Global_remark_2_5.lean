-- Prove2me | solution 1 for RieszMF.Global.remark_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:35:46.286152+00:00
-- url     : https://prove2.me/submissions/60d11ffe-e327-4c1a-80ae-d44c4ec23e06

import Mathlib
import Definitions.hex_bb.hex_56.Def_RieszMF_Global_Setting
open MeasureTheory Set Metric
open scoped ENNReal

namespace R25

lemma nontriv {d : ℕ} (hd : 1 ≤ d) : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

lemma ball_integral {d : ℕ} (hd : 1 ≤ d) {a R : ℝ} (ha : a < d) (hR : 0 < R) :
    ∫ z : EuclideanSpace ℝ (Fin d), (Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖ =
      d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (R ^ ((d:ℝ) - a) / ((d:ℝ) - a)) := by
  have := nontriv hd
  rw [integral_fun_norm_addHaar volume]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  rw [mul_assoc]
  congr 2
  have h1 : ∫ y in Ioi (0:ℝ), y ^ (d - 1) * (Iio R).indicator (fun y : ℝ => y ^ (-a)) y
      = ∫ y in Ioi (0:ℝ), (Iio R).indicator (fun y : ℝ => y ^ (d - 1) * y ^ (-a)) y := by
    congr 1; ext y; rw [Set.indicator_mul_right]
  rw [h1, setIntegral_indicator measurableSet_Iio]
  have h2 : Ioi (0:ℝ) ∩ Iio R = Ioo 0 R := by ext; simp
  rw [h2, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
  have h3 : ∫ y in (0:ℝ)..R, y ^ (d - 1) * y ^ (-a) = ∫ y in (0:ℝ)..R, y ^ ((d:ℝ) - 1 - a) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with y hy
    rw [uIoc_of_le hR.le] at hy
    have hy0 : 0 < y := hy.1
    rw [← Real.rpow_natCast, ← Real.rpow_add hy0]
    congr 1
    rw [Nat.cast_sub hd]; push_cast; ring
  rw [h3, integral_rpow (Or.inl (by linarith))]
  have h4 : (d:ℝ) - 1 - a + 1 = d - a := by ring
  rw [h4, Real.zero_rpow (by linarith), sub_zero]

lemma ball_integrable {d : ℕ} (hd : 1 ≤ d) {a R : ℝ} (ha : a < d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) => (Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖) := by
  have : (fun z : EuclideanSpace ℝ (Fin d) => (Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖)
      = (ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun z => ‖z‖ ^ (-a)) := by
    ext z; simp [indicator, mem_ball_zero_iff]
  rw [this, integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := a) (by rw [finrank_euclideanSpace_fin]; exact hd)
    (by rw [finrank_euclideanSpace_fin]; exact ha) ?_ (measurable_norm.pow_const _).aestronglyMeasurable
  filter_upwards with z
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

lemma algebra_id {A B a d : ℝ} (hA : 0 < A) (hB : 0 < B) (hd : 0 < d) :
    B * ((A / B) ^ (1 / d)) ^ (d - a) = A ^ (1 - a / d) * B ^ (a / d) ∧
    A * ((A / B) ^ (1 / d)) ^ (-a) = A ^ (1 - a / d) * B ^ (a / d) := by
  have hAB : 0 < A / B := div_pos hA hB
  rw [← Real.rpow_mul hAB.le, ← Real.rpow_mul hAB.le]
  have eA : A = Real.exp (Real.log A) := (Real.exp_log hA).symm
  have eB : B = Real.exp (Real.log B) := (Real.exp_log hB).symm
  simp only [Real.rpow_def_of_pos hAB, Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hB,
    Real.log_div hA.ne' hB.ne']
  constructor
  · rw [show B * Real.exp ((Real.log A - Real.log B) * (1 / d * (d - a)))
        = Real.exp (Real.log B) * Real.exp ((Real.log A - Real.log B) * (1 / d * (d - a))) by
        rw [← eB]]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp; ring
  · rw [show A * Real.exp ((Real.log A - Real.log B) * (1 / d * -a))
        = Real.exp (Real.log A) * Real.exp ((Real.log A - Real.log B) * (1 / d * -a)) by
        rw [← eA]]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp; ring


lemma kernel_bound {d : ℕ} (hd : 1 ≤ d) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : EuclideanSpace ℝ (Fin d) → F} {C1 a : ℝ} (hC1 : 0 ≤ C1) (ha : 0 ≤ a) (had : a < d)
    (hK : ∀ z, z ≠ 0 → ‖K z‖ ≤ C1 * ‖z‖ ^ (-a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, MemLp f 1 volume → MemLp f ⊤ volume →
      ∀ x, ‖∫ y, f y • K (x - y)‖ ≤
        C * (eLpNorm f 1 volume).toReal ^ (1 - a / d) * (eLpNorm f ⊤ volume).toReal ^ (a / d) := by
  have := nontriv hd
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  set I : ℝ := d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (d - a) with hI
  have hI0 : 0 ≤ I := div_nonneg (mul_nonneg hdpos.le measureReal_nonneg) (by linarith)
  refine ⟨C1 * (I + 1), mul_nonneg hC1 (by linarith), ?_⟩
  intro f hf1 hfi x
  set A := (eLpNorm f 1 volume).toReal with hA
  set B := (eLpNorm f ⊤ volume).toReal with hB
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  -- degenerate case
  by_cases hdeg : A = 0 ∨ B = 0
  · have hf0 : f =ᵐ[volume] 0 := by
      rcases hdeg with h | h
      · have : eLpNorm f 1 volume = 0 := by
          rcases (ENNReal.toReal_eq_zero_iff _).1 h with h' | h'
          · exact h'
          · exact absurd h' hf1.eLpNorm_lt_top.ne
        exact (eLpNorm_eq_zero_iff hf1.aestronglyMeasurable one_ne_zero).1 this
      · have : eLpNorm f ⊤ volume = 0 := by
          rcases (ENNReal.toReal_eq_zero_iff _).1 h with h' | h'
          · exact h'
          · exact absurd h' hfi.eLpNorm_lt_top.ne
        exact (eLpNorm_eq_zero_iff hfi.aestronglyMeasurable ENNReal.top_ne_zero).1 this
    have : ∫ y, f y • K (x - y) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hf0] with y hy
      simp [hy]
    rw [this, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC1 (by linarith)) (Real.rpow_nonneg hA0 _))
      (Real.rpow_nonneg hB0 _)
  push Not at hdeg
  have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hdeg.1)
  have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hdeg.2)
  set R : ℝ := (A / B) ^ (1 / (d:ℝ)) with hR
  have hRpos : 0 < R := Real.rpow_pos_of_pos (div_pos hApos hBpos) _
  set ind : ℝ → ℝ := (Iio R).indicator (fun y : ℝ => y ^ (-a)) with hind
  have ind_nonneg : ∀ t, 0 ≤ t → 0 ≤ ind t := fun t ht => by
    simp only [hind, indicator]; split_ifs
    · exact Real.rpow_nonneg ht _
    · exact le_refl _
  -- pointwise bound
  set Φ1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z => ENNReal.ofReal (C1 * ind ‖z‖) with hΦ1
  set Φ2 : ℝ≥0∞ := ENNReal.ofReal (C1 * R ^ (-a)) with hΦ2
  have hpt : ∀ y, y ≠ x → ENNReal.ofReal ‖f y • K (x - y)‖ ≤ ‖f y‖ₑ * (Φ1 (x - y) + Φ2) := by
    intro y hy
    have hz : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
    rw [norm_smul, Real.norm_eq_abs, Real.enorm_eq_ofReal_abs]
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
    gcongr
    rw [hΦ1, hΦ2, ← ENNReal.ofReal_add (mul_nonneg hC1 (ind_nonneg _ (norm_nonneg _)))
      (mul_nonneg hC1 (Real.rpow_nonneg hRpos.le _))]
    apply ENNReal.ofReal_le_ofReal
    refine (hK _ hz).trans ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hC1
    simp only [hind, indicator, mem_Iio]
    split_ifs with h
    · linarith [Real.rpow_nonneg hRpos.le (-a)]
    · push Not at h
      rw [zero_add]
      exact Real.rpow_le_rpow_of_nonpos hRpos h (by linarith)
  have hnull : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), y ≠ x := by
    rw [ae_iff]; simp
  have hmeasΦ1 : Measurable Φ1 := by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.const_mul
    exact (Measurable.indicator (measurable_id.pow_const _) measurableSet_Iio).comp measurable_norm
  -- integral of Φ1
  have hΦ1int : ∫⁻ z, Φ1 z = ENNReal.ofReal (C1 * (I * R ^ ((d:ℝ) - a))) := by
    rw [hΦ1, ← ofReal_integral_eq_lintegral_ofReal ((ball_integrable hd had).const_mul C1)
      (Filter.Eventually.of_forall fun z => mul_nonneg hC1 (ind_nonneg _ (norm_nonneg _)))]
    congr 1
    rw [integral_const_mul, ball_integral hd had hRpos, hI]
    ring
  have hess : eLpNormEssSup f volume = ENNReal.ofReal B := by
    rw [hB, eLpNorm_exponent_top, ENNReal.ofReal_toReal]
    rw [← eLpNorm_exponent_top]; exact hfi.eLpNorm_lt_top.ne
  have hone : ∫⁻ y, ‖f y‖ₑ = ENNReal.ofReal A := by
    rw [hA, ← eLpNorm_one_eq_lintegral_enorm, ENNReal.ofReal_toReal hf1.eLpNorm_lt_top.ne]
  have key : ∫⁻ y, ENNReal.ofReal ‖f y • K (x - y)‖ ≤
      ENNReal.ofReal (B * (C1 * (I * R ^ ((d:ℝ) - a))) + A * (C1 * R ^ (-a))) := by
    calc ∫⁻ y, ENNReal.ofReal ‖f y • K (x - y)‖
        ≤ ∫⁻ y, ‖f y‖ₑ * (Φ1 (x - y) + Φ2) := by
          apply lintegral_mono_ae
          filter_upwards [hnull] with y hy using hpt y hy
      _ = ∫⁻ y, ‖f y‖ₑ * Φ1 (x - y) + ‖f y‖ₑ * Φ2 := by
          congr 1; ext y; rw [mul_add]
      _ = (∫⁻ y, ‖f y‖ₑ * Φ1 (x - y)) + ∫⁻ y, ‖f y‖ₑ * Φ2 := by
          apply lintegral_add_left'
          exact hf1.aestronglyMeasurable.enorm.mul
            (hmeasΦ1.comp (measurable_const.sub measurable_id)).aemeasurable
      _ ≤ (∫⁻ y, eLpNormEssSup f volume * Φ1 (x - y)) + ∫⁻ y, ‖f y‖ₑ * Φ2 := by
          gcongr ?_ + _
          apply lintegral_mono_ae
          filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with y hy
          gcongr
      _ = ENNReal.ofReal B * ENNReal.ofReal (C1 * (I * R ^ ((d:ℝ) - a)))
            + ENNReal.ofReal A * Φ2 := by
          rw [lintegral_const_mul _ (show Measurable (fun y => Φ1 (x - y)) from hmeasΦ1.comp (measurable_const.sub measurable_id)),
            lintegral_mul_const' _ _ (by simp [hΦ2]), hone, hess]
          congr 2
          rw [← hΦ1int]
          exact lintegral_sub_left_eq_self Φ1 x
      _ = _ := by
          rw [hΦ2, ← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_add]
          · exact mul_nonneg hB0 (mul_nonneg hC1 (mul_nonneg hI0 (Real.rpow_nonneg hRpos.le _)))
          · exact mul_nonneg hA0 (mul_nonneg hC1 (Real.rpow_nonneg hRpos.le _))
  have hfinal := (norm_integral_le_lintegral_norm (fun y => f y • K (x - y))).trans
    (ENNReal.toReal_le_of_le_ofReal (by
      exact add_nonneg (mul_nonneg hB0 (mul_nonneg hC1 (mul_nonneg hI0 (Real.rpow_nonneg hRpos.le _))))
        (mul_nonneg hA0 (mul_nonneg hC1 (Real.rpow_nonneg hRpos.le _)))) key)
  refine hfinal.trans (le_of_eq ?_)
  obtain ⟨e1, e2⟩ := algebra_id (a := a) hApos hBpos hdpos
  rw [hR]
  calc B * (C1 * (I * ((A / B) ^ (1 / (d:ℝ))) ^ ((d:ℝ) - a))) + A * (C1 * ((A / B) ^ (1 / (d:ℝ))) ^ (-a))
      = C1 * I * (B * ((A / B) ^ (1 / (d:ℝ))) ^ ((d:ℝ) - a)) + C1 * (A * ((A / B) ^ (1 / (d:ℝ))) ^ (-a)) := by ring
    _ = _ := by rw [e1, e2]; ring

end R25

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

theorem solution :
    ∀ (d : ℕ) (s : ℝ), 0 ≤ s → s < (d : ℝ) →
    ∀ g : RieszMF.Linear.E d → ℝ, RieszMF.Linear.AssumpIV d s g →
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) < (d : ℝ) - s →
    ∃ C : ℝ,
    ∀ f : RieszMF.Linear.E d → ℝ, MemLp f 1 volume → MemLp f ⊤ volume →
    ∀ x : RieszMF.Linear.E d,
      ‖∫ y, f y • iteratedFDeriv ℝ k g (x - y)‖ ≤
        C * (eLpNorm f 1 volume).toReal ^ (1 - (s + k) / (d : ℝ)) *
          (eLpNorm f ⊤ volume).toReal ^ ((s + k) / (d : ℝ)) := by
  intro d s hs hsd g hg k hk hkd
  have hd : 1 ≤ d := by
    have : (0:ℝ) < d := lt_of_le_of_lt hs hsd
    exact_mod_cast this
  obtain ⟨C0, hC0⟩ := hg.2 k
  have hk0 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hK : ∀ z : RieszMF.Linear.E d, z ≠ 0 →
      ‖iteratedFDeriv ℝ k g z‖ ≤ max C0 0 * ‖z‖ ^ (-(s + k)) := by
    intro z hz
    have h := hC0 z hz
    have hne : ¬ (s = 0 ∧ k = 0) := fun h' => by omega
    rw [if_neg hne, mul_zero, add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨C, -, hC⟩ := R25.kernel_bound hd (le_max_right C0 0) (by positivity) (by linarith) hK
  exact ⟨C, hC⟩
