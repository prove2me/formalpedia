-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.prefix_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:51:12.002639+00:00
-- url     : https://prove2.me/submissions/e286df2f-9b5c-413e-afbb-1cf6c02d9246

import Definitions.hex_cf.hex_e8.Def_WangRenyiEntropy_Noninteger_SamplingExperiment
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace POIS
open WangRenyiEntropy.Noninteger
lemma pw_meas {d : ℕ} (s : Set (PoissonWord d)) : MeasurableSet s := by
  have h : ∀ a, MeasurableSet[MeasurableSpace.map (Sigma.mk a) inferInstance] s :=
    fun a => (Set.to_countable (Sigma.mk a ⁻¹' s)).measurableSet
  exact MeasurableSpace.measurableSet_iInf.2 h
instance pw_msc {d : ℕ} : MeasurableSingletonClass (PoissonWord d) := ⟨fun _ => pw_meas _⟩
lemma poi_apply (r : ℝ≥0) (T : Set ℕ) :
    poissonMeasure r T = ∑' N, poissonMeasure r {N} * T.indicator 1 N := by
  rw [poissonMeasure, Measure.sum_apply _ (Set.to_countable T).measurableSet]
  congr 1; ext N
  rw [Measure.sum_smul_dirac_singleton, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (Set.to_countable T).measurableSet]
lemma poi_tsum (r : ℝ≥0) : ∑' N, poissonMeasure r {N} = 1 := by
  have := poi_apply r Set.univ
  simp only [Set.indicator_univ, Pi.one_apply, mul_one] at this
  rw [← this, measure_univ]
lemma pwl_lintegral {d : ℕ} (M : ℝ) (p : Law d) (f : PoissonWord d → ℝ≥0∞) :
    ∫⁻ w, f w ∂poissonWordLaw M p =
      ∑' N, ∑ u : Word d N, poissonMeasure (Real.toNNReal M) {N} *
        ENNReal.ofReal (∏ j, p.val (u j)) * f ⟨N, u⟩ := by
  rw [poissonWordLaw, lintegral_sum_measure, ENNReal.tsum_sigma']
  congr 1; ext N
  rw [tsum_fintype]
  congr 1; ext u
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
lemma mult_lintegral {d n : ℕ} (p : Law d) (f : Word d n → ℝ≥0∞) :
    ∫⁻ w, f w ∂multinomialLaw n p = ∑ u : Word d n, ENNReal.ofReal (∏ j, p.val (u j)) * f u := by
  rw [multinomialLaw, lintegral_finsetSum_measure]
  congr 1; ext u
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
lemma sum_word_prod {d k : ℕ} (p : Law d) :
    ∑ u : Word d k, ENNReal.ofReal (∏ j, p.val (u j)) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => Finset.prod_nonneg fun j _ => p.2.1 _)]
  rw [← Fintype.sum_pow (fun i => p.val i) k, p.2.2, one_pow, ENNReal.ofReal_one]
lemma mult_total {d n : ℕ} (p : Law d) : multinomialLaw n p Set.univ = 1 := by
  rw [← setLIntegral_one, Measure.restrict_univ, mult_lintegral]
  simp only [mul_one]; exact sum_word_prod p
lemma success_le_one {d n : ℕ} (p : Law d) (A : Estimator (Word d n)) (t ε : ℝ) :
    successProbability (multinomialLaw n p) A t ε ≤ 1 := by
  unfold successProbability
  calc ∫⁻ w, (A w : Measure ℝ) {z | |z - t| ≤ ε} ∂multinomialLaw n p
      ≤ ∫⁻ w, 1 ∂multinomialLaw n p := lintegral_mono fun w => prob_le_one
    _ = 1 := by rw [lintegral_one, mult_total]
lemma sum_split {d n k : ℕ} (p : Law d) (g : Word d n → ℝ≥0∞) :
    ∑ u : Word d (n + k), ENNReal.ofReal (∏ j, p.val (u j)) * g (fun j => u (Fin.castAdd k j)) =
      ∑ u : Word d n, ENNReal.ofReal (∏ j, p.val (u j)) * g u := by
  rw [← (Fin.appendEquiv n k).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u1 _ => ?_
  simp only [Fin.appendEquiv_apply, Fin.append_left]
  have : ∀ u2 : Word d k, ENNReal.ofReal (∏ j, p.val (Fin.append u1 u2 j)) =
      ENNReal.ofReal (∏ j, p.val (u1 j)) * ENNReal.ofReal (∏ j, p.val (u2 j)) := by
    intro u2
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => p.2.1 _)]
  simp_rw [this]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_word_prod, mul_one]
end POIS
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
open WangRenyiEntropy.Noninteger POIS
noncomputable def prefixEst {d n : ℕ} (A : Estimator (Word d n)) : Estimator (PoissonWord d) :=
  fun w => if h : n ≤ w.1 then A (fun j => w.2 (Fin.castLE h j))
    else (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ)
theorem solution (d n : ℕ) (A : Estimator (Word d n)) :
    ∃ A' : Estimator (PoissonWord d), ∀ (M : ℝ) (p : Law d) (target ε : ℝ), 0 ≤ M →
      successProbability (multinomialLaw n p) A target ε ≤
        successProbability (poissonWordLaw M p) A' target ε +
          poissonMeasure (Real.toNNReal M) {k | k < n} := by
  refine ⟨prefixEst A, fun M p t ε _ => ?_⟩
  set S : Set ℝ := {z | |z - t| ≤ ε}
  set s := successProbability (multinomialLaw n p) A t ε with hs
  set r := Real.toNNReal M
  have hs1 : s ≤ 1 := success_le_one p A t ε
  have hinner : ∀ N, n ≤ N → ∑ u : Word d N, poissonMeasure r {N} *
      ENNReal.ofReal (∏ j, p.val (u j)) * (prefixEst A ⟨N, u⟩ : Measure ℝ) S =
      poissonMeasure r {N} * s := by
    intro N hN
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    have : ∀ u : Word d (n + k), (prefixEst A ⟨n + k, u⟩ : Measure ℝ) S =
        (A (fun j => u (Fin.castAdd k j)) : Measure ℝ) S := by
      intro u
      have e : prefixEst A ⟨n + k, u⟩ = A (fun j => u (Fin.castAdd k j)) := dif_pos hN
      rw [e]
    simp_rw [this]
    rw [sum_split p (fun v => (A v : Measure ℝ) S), hs, successProbability, mult_lintegral]
  have hpoi : successProbability (poissonWordLaw M p) (prefixEst A) t ε ≥
      ∑' N, poissonMeasure r {N} * (if n ≤ N then s else 0) := by
    unfold successProbability
    rw [pwl_lintegral]
    refine ENNReal.tsum_le_tsum fun N => ?_
    split_ifs with hN
    · rw [hinner N hN]
    · simp
  have hlow : poissonMeasure r {k | k < n} =
      ∑' N, poissonMeasure r {N} * (if N < n then 1 else 0) := by
    rw [poi_apply]
    congr 1; ext N
    by_cases h : N < n <;> simp [Set.indicator, h]
  calc s = ∑' N, poissonMeasure r {N} * s := by rw [ENNReal.tsum_mul_right, poi_tsum, one_mul]
    _ ≤ ∑' N, (poissonMeasure r {N} * (if n ≤ N then s else 0) +
          poissonMeasure r {N} * (if N < n then 1 else 0)) := by
        refine ENNReal.tsum_le_tsum fun N => ?_
        rw [← mul_add]
        gcongr
        by_cases h : n ≤ N
        · simp [h, Nat.not_lt.2 h]
        · simp [h, Nat.lt_of_not_le h, hs1]
    _ ≤ _ := by rw [ENNReal.tsum_add, ← hlow]; exact add_le_add_left hpoi _
