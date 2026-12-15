-- Prove2me | solution 1 for NSChernoff.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T17:32:21.736393+00:00
-- url     : https://prove2.me/submissions/b9276325-5d2b-46aa-8199-f4cd75d00aa8

import Mathlib
import Definitions.hex_47.hex_f1.Def_NSChernoff_Classical
import Theorems.hex_6f.hex_51.Thm_NSChernoff_eq_7
import Theorems.hex_40.hex_de.Thm_NSChernoff_appendix_step3_upper
import Theorems.hex_06.hex_67.Thm_NSChernoff_appendix_step5_lower

open MeasureTheory Filter Topology NSChernoff
open scoped ENNReal

private lemma lintegral_pi_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ] :
    ∀ (n : ℕ) (f : Fin n → Ω → ℝ≥0∞), (∀ j, Measurable (f j)) →
      ∫⁻ ω, ∏ j : Fin n, f j (ω j) ∂(prodMeasure μ n) = ∏ j : Fin n, ∫⁻ x, f j x ∂μ
  | 0, _, _ => by
      simp [prodMeasure]
  | n + 1, f, hf => by
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
      have hprod_meas : Measurable (fun ω : Fin (n + 1) → Ω => ∏ j : Fin (n + 1), f j (ω j)) :=
        Finset.measurable_prod _ fun j _ => (hf j).comp (measurable_pi_apply j)
      have h1 : ∫⁻ ω, ∏ j : Fin (n + 1), f j (ω j) ∂(prodMeasure μ (n + 1)) =
          ∫⁻ p : Ω × (Fin n → Ω), f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
            ∂(μ.prod (prodMeasure μ n)) := by
        rw [← hmp.lintegral_comp hprod_meas]
        refine lintegral_congr fun p => ?_
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
      rw [h1]
      have h_pair_meas : Measurable (fun p : Ω × (Fin n → Ω) =>
          f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) :=
        ((hf 0).comp measurable_fst).mul
          (Finset.measurable_prod _ fun j _ =>
            (hf j.succ).comp ((measurable_pi_apply j).comp measurable_snd))
      rw [lintegral_prod _ h_pair_meas.aemeasurable]
      have h_inner : ∀ x : Ω,
          ∫⁻ y : Fin n → Ω, f 0 x * ∏ j : Fin n, f j.succ (y j) ∂(prodMeasure μ n) =
            f 0 x * ∏ j : Fin n, ∫⁻ z, f j.succ z ∂μ := by
        intro x
        rw [lintegral_const_mul _
          (Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)),
          lintegral_pi_prod μ n (fun j => f j.succ) (fun j => hf j.succ)]
      simp_rw [h_inner]
      rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

private lemma prodMeasure_withDensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (p : Ω → ℝ≥0∞) (hp : Measurable p) (n : ℕ)
    [IsFiniteMeasure (μ.withDensity p)] :
    prodMeasure (μ.withDensity p) n = (prodMeasure μ n).withDensity (fun ω => ∏ j, p (ω j)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h_ind : ∀ ω : Fin n → Ω,
      (Set.univ.pi s).indicator (fun ω => ∏ j, p (ω j)) ω =
        ∏ j : Fin n, (s j).indicator p (ω j) := by
    intro ω
    by_cases hω : ω ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hω]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (hω j (Set.mem_univ j))]
    · rw [Set.indicator_of_notMem hω]
      simp only [Set.mem_univ_pi, not_forall] at hω
      obtain ⟨j, hj⟩ := hω
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj p)
  simp_rw [h_ind]
  rw [lintegral_pi_prod μ n (fun j => (s j).indicator p) (fun j => hp.indicator (hs j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [lintegral_indicator (hs j), withDensity_apply _ (hs j)]

private lemma ereal_coe_mul_le {c : ℝ} (hc : 0 ≤ c) {x y : EReal} (hxy : x ≤ y) :
    (c : EReal) * x ≤ (c : EReal) * y := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  cases x <;> cases y
  · exact le_rfl
  · rw [EReal.coe_mul_bot_of_pos hc_pos]; exact bot_le
  · rw [EReal.coe_mul_bot_of_pos hc_pos]; exact bot_le
  · exact absurd hxy (by simp)
  · rw [← EReal.coe_mul, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hxy) hc)
  · rw [EReal.coe_mul_top_of_pos hc_pos]; exact le_top
  · exact absurd hxy (by simp)
  · exact absurd hxy (by simp)
  · exact le_rfl

private lemma normLog_mono (n : ℕ) {x y : ℝ≥0∞} (hxy : x ≤ y) :
    normLog n x ≤ normLog n y := by
  unfold normLog
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  exact ereal_coe_mul_le hn (ENNReal.log_monotone hxy)

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P0 P1 : Measure Ω)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] :
    Tendsto (fun n : ℕ => normLog n (bayesErr (prodMeasure P0 n) (prodMeasure P1 n))) atTop
      (𝓝 (chernoffExponent P0 P1)) := by
  let μ : Measure Ω := P0 + P1
  have hP0_ac : P0 ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hP1_ac : P1 ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hP0_wd : P0 = μ.withDensity (dens0 P0 P1) := (Measure.withDensity_rnDeriv_eq P0 μ hP0_ac).symm
  have hP1_wd : P1 = μ.withDensity (dens1 P0 P1) := (Measure.withDensity_rnDeriv_eq P1 μ hP1_ac).symm
  have hp0_meas : Measurable (dens0 P0 P1) := Measure.measurable_rnDeriv _ _
  have hp1_meas : Measurable (dens1 P0 P1) := Measure.measurable_rnDeriv _ _
  have h_bayes_eq : ∀ n : ℕ,
      bayesErr (prodMeasure P0 n) (prodMeasure P1 n) =
        testErr (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n) := by
    intro n
    have hP0n_wd : prodMeasure P0 n =
        (prodMeasure μ n).withDensity (fun ω => ∏ j, dens0 P0 P1 (ω j)) := by
      have : IsFiniteMeasure (μ.withDensity (dens0 P0 P1)) := hP0_wd ▸ inferInstance
      conv_lhs => rw [hP0_wd]
      exact prodMeasure_withDensity μ (dens0 P0 P1) hp0_meas n
    have hP1n_wd : prodMeasure P1 n =
        (prodMeasure μ n).withDensity (fun ω => ∏ j, dens1 P0 P1 (ω j)) := by
      have : IsFiniteMeasure (μ.withDensity (dens1 P0 P1)) := hP1_wd ▸ inferInstance
      conv_lhs => rw [hP1_wd]
      exact prodMeasure_withDensity μ (dens1 P0 P1) hp1_meas n
    have hp0n_meas : Measurable (fun ω : Fin n → Ω => ∏ j, dens0 P0 P1 (ω j)) :=
      Finset.measurable_prod _ fun j _ => hp0_meas.comp (measurable_pi_apply j)
    have hp1n_meas : Measurable (fun ω : Fin n → Ω => ∏ j, dens1 P0 P1 (ω j)) :=
      Finset.measurable_prod _ fun j _ => hp1_meas.comp (measurable_pi_apply j)
    exact (NSChernoff.eq_7 (prodMeasure P0 n) (prodMeasure P1 n) (prodMeasure μ n)
      (fun ω => ∏ j, dens0 P0 P1 (ω j)) (fun ω => ∏ j, dens1 P0 P1 (ω j))
      hp0n_meas hp1n_meas hP0n_wd hP1n_wd).1
  have h_ml_test : ∀ n : ℕ, IsTestFn (mlTest P0 P1 n) := by
    intro n
    have hp0n_meas : Measurable (fun ω : Fin n → Ω => ∏ j, dens0 P0 P1 (ω j)) :=
      Finset.measurable_prod _ fun j _ => hp0_meas.comp (measurable_pi_apply j)
    have hp1n_meas : Measurable (fun ω : Fin n → Ω => ∏ j, dens1 P0 P1 (ω j)) :=
      Finset.measurable_prod _ fun j _ => hp1_meas.comp (measurable_pi_apply j)
    refine ⟨?_, fun ω => ?_⟩
    · unfold mlTest mlTestOf
      exact Measurable.ite (measurableSet_lt hp0n_meas hp1n_meas) measurable_const measurable_const
    · unfold mlTest mlTestOf
      split_ifs <;> norm_num
  have h_liminf : chernoffExponent P0 P1 ≤
      liminf (fun n : ℕ => normLog n (bayesErr (prodMeasure P0 n) (prodMeasure P1 n))) atTop := by
    simp_rw [h_bayes_eq]
    exact (NSChernoff.appendix_step5_lower P0 P1 (fun n => mlTest P0 P1 n) h_ml_test).2
  have h_limsup :
      limsup (fun n : ℕ => normLog n (bayesErr (prodMeasure P0 n) (prodMeasure P1 n))) atTop ≤
        chernoffExponent P0 P1 := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [h_bayes_eq n]
    have h_half : testErr (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n) ≤
        testErrSum (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n) := by
      unfold testErr testErrSum
      calc 2⁻¹ * (∫⁻ ω, ENNReal.ofReal (mlTest P0 P1 n ω) ∂prodMeasure P0 n +
              ∫⁻ ω, ENNReal.ofReal (1 - mlTest P0 P1 n ω) ∂prodMeasure P1 n)
          ≤ 1 * (∫⁻ ω, ENNReal.ofReal (mlTest P0 P1 n ω) ∂prodMeasure P0 n +
              ∫⁻ ω, ENNReal.ofReal (1 - mlTest P0 P1 n ω) ∂prodMeasure P1 n) := by
            gcongr
            exact ENNReal.inv_le_one.mpr (by norm_num)
        _ = _ := one_mul _
    exact (normLog_mono n h_half).trans (NSChernoff.appendix_step3_upper P0 P1 n hn).2
  exact tendsto_of_le_liminf_of_limsup_le h_liminf h_limsup
