-- Prove2me | solution 1 for InterferenceDecision.conv_inLaw_mul
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:28:23.045411+00:00
-- url     : https://prove2.me/submissions/f3b7eaf3-e77e-4b11-922d-14339273c6c1

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal BoundedContinuousFunction

namespace CONVp
open InterferenceDecision

/-- empirical law of a finite weighted statistic -/
noncomputable def emp {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : Measure ℝ :=
  ∑ ω, ENNReal.ofReal (w ω) • Measure.dirac (f ω)

lemma emp_univ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) : emp w f Set.univ = 1 := by
  simp only [emp, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => hw0 ω), hw1, ENNReal.ofReal_one]

lemma emp_isProb {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) : IsProbabilityMeasure (emp w f) := ⟨emp_univ w f hw0 hw1⟩

lemma emp_integral {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (h : ℝ → E) :
    ∫ x, h x ∂(emp w f) = ∑ ω, w ω • h (f ω) := by
  unfold emp
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw0 ω)]
  · intro ω _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact integrable_dirac (by simp)

lemma emp_charFun {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (t : ℝ) :
    charFun (emp w f) t = ∑ ω, (w ω : ℂ) * Complex.exp (((t * f ω : ℝ) : ℂ) * Complex.I) := by
  rw [charFun_apply_real, emp_integral w f hw0]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Complex.real_smul]; push_cast; ring_nf

/-- a probability measure as an element of `ProbabilityMeasure ℝ` -/
noncomputable def muP (μ : Measure ℝ) [IsProbabilityMeasure μ] : ProbabilityMeasure ℝ :=
  ⟨μ, inferInstance⟩

/-- the empirical probability measures -/
noncomputable def empP {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ) (f : ∀ N, Ω N → ℝ)
    (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1) (N : ℕ) : ProbabilityMeasure ℝ :=
  ⟨emp (w N) (f N), emp_isProb _ _ (hw0 N) (hw1 N)⟩

lemma convInLaw_iff {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ) (f : ∀ N, Ω N → ℝ)
    (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ConvInLaw w f μ ↔ Tendsto (empP w f hw0 hw1) atTop (𝓝 (muP μ)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  unfold ConvInLaw
  refine forall_congr' fun h => ?_
  have : ∀ N, ∫ x, h x ∂((empP w f hw0 hw1 N : ProbabilityMeasure ℝ) : Measure ℝ) =
      ∑ ω, w N ω * h (f N ω) := by
    intro N
    show ∫ x, h x ∂(emp (w N) (f N)) = _
    rw [emp_integral _ _ (hw0 N)]; simp [smul_eq_mul]
  simp_rw [this]
  rfl

lemma convInLaw_iff_charFun {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ)
    (f : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ConvInLaw w f μ ↔ ∀ t : ℝ, Tendsto (fun N => ∑ ω, (w N ω : ℂ) *
      Complex.exp (((t * f N ω : ℝ) : ℂ) * Complex.I)) atTop (𝓝 (charFun μ t)) := by
  rw [convInLaw_iff w f hw0 hw1 μ, ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  refine forall_congr' fun t => ?_
  have : ∀ N, charFun ((empP w f hw0 hw1 N : ProbabilityMeasure ℝ) : Measure ℝ) t =
      ∑ ω, (w N ω : ℂ) * Complex.exp (((t * f N ω : ℝ) : ℂ) * Complex.I) := fun N =>
    emp_charFun _ _ (hw0 N) t
  simp_rw [this]
  rfl


lemma probOf_nonneg {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (E : Ω → Prop) :
    0 ≤ probOf w E := by
  classical
  unfold probOf
  exact Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [hw0 ω]

lemma probOf_le_add {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (E A B : Ω → Prop)
    (h : ∀ ω, E ω → A ω ∨ B ω) : probOf w E ≤ probOf w A + probOf w B := by
  classical
  unfold probOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have := hw0 ω
  by_cases hE : E ω
  · rcases h ω hE with hA | hB
    · by_cases hB : B ω <;> simp [hE, hA, hB] <;> linarith
    · by_cases hA : A ω <;> simp [hE, hA, hB] <;> linarith
  · by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hE, hA, hB] <;> linarith


lemma norm_cexp_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (by simp)

lemma norm_cexp_sub_le_two (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num

lemma tendsto_of_close {A B : ℕ → ℂ} {L : ℂ} (hA : Tendsto A atTop (𝓝 L))
    (h : ∀ ε > 0, ∀ᶠ N in atTop, ‖B N - A N‖ < ε) : Tendsto B atTop (𝓝 L) := by
  have h0 : Tendsto (fun N => B N - A N) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [h ε hε] with N hN; simpa [dist_eq_norm] using hN
  simpa using hA.add h0

lemma probOf_eq_sum {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] :
    probOf w E = ∑ ω, if E ω then w ω else 0 := by
  unfold probOf; congr 1; funext ω; by_cases h : E ω <;> simp [h]

lemma term_bound (w : ℝ) (hw : 0 ≤ w) (a b : ℝ) (B : ℝ) (P : Prop) [Decidable P]
    (hB : 0 ≤ B) (h : ¬ P → |a - b| ≤ B) :
    ‖(w : ℂ) * Complex.exp ((a : ℂ) * Complex.I) - (w : ℂ) * Complex.exp ((b : ℂ) * Complex.I)‖ ≤
      (if P then 2 * w else 0) + w * B := by
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  by_cases hP : P
  · simp only [hP, if_true]
    nlinarith [norm_cexp_sub_le_two a b, mul_nonneg hw hB]
  · simp only [hP, if_false, zero_add]
    exact mul_le_mul_of_nonneg_left ((norm_cexp_sub_le a b).trans (h hP)) hw

lemma sum_exp_diff_le {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (U V : Ω → ℝ) (t η : ℝ) (hη : 0 ≤ η) :
    ‖∑ ω, (w ω : ℂ) * Complex.exp (((t * V ω : ℝ) : ℂ) * Complex.I) -
      ∑ ω, (w ω : ℂ) * Complex.exp (((t * U ω : ℝ) : ℂ) * Complex.I)‖ ≤
      2 * probOf w (fun ω => η < |V ω - U ω|) + |t| * η := by
  classical
  rw [probOf_eq_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ ω, ‖(w ω : ℂ) * Complex.exp (((t * V ω : ℝ) : ℂ) * Complex.I) -
        (w ω : ℂ) * Complex.exp (((t * U ω : ℝ) : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ ≤ ∑ ω, ((if η < |V ω - U ω| then 2 * w ω else 0) + w ω * (|t| * η)) := by
        refine Finset.sum_le_sum fun ω _ => term_bound _ (hw0 ω) _ _ _ _
          (mul_nonneg (abs_nonneg t) hη) fun hP => ?_
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (not_lt.1 hP) (abs_nonneg t)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs <;> simp

end CONVp

namespace CONVp
open InterferenceDecision

lemma term_bound2 (w : ℝ) (hw : 0 ≤ w) (a b : ℝ) (B : ℝ) (P : Prop) [Decidable P]
    (hB : 0 ≤ B) (h : ¬ P → min 2 |a - b| ≤ B) :
    ‖(w : ℂ) * Complex.exp ((a : ℂ) * Complex.I) - (w : ℂ) * Complex.exp ((b : ℂ) * Complex.I)‖ ≤
      (if P then 2 * w else 0) + w * B := by
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  by_cases hP : P
  · simp only [hP, if_true]
    nlinarith [norm_cexp_sub_le_two a b, mul_nonneg hw hB]
  · simp only [hP, if_false, zero_add]
    exact mul_le_mul_of_nonneg_left
      ((le_min (norm_cexp_sub_le_two a b) (norm_cexp_sub_le a b)).trans (h hP)) hw

/-- the bounded continuous function `x ↦ min 2 (c |x|)` -/
noncomputable def gB (c : ℝ) (hc : 0 ≤ c) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min 2 (c * |x|)) (by fun_prop) 2
    (fun x => by
      rw [Real.norm_of_nonneg (le_min (by norm_num) (mul_nonneg hc (abs_nonneg x)))]
      exact min_le_left _ _)

lemma gB_apply (c : ℝ) (hc : 0 ≤ c) (x : ℝ) : gB c hc x = min 2 (c * |x|) := rfl

lemma integral_gB_tendsto (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ x, gB (|t| * (1 / ((n : ℝ) + 1))) (by positivity) x ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun (n : ℕ) (x : ℝ) => gB (|t| * (1 / ((n : ℝ) + 1))) (by positivity) x)
    (f := fun _ => (0 : ℝ)) (fun _ => 2)
    (fun n => (gB (|t| * (1 / ((n : ℝ) + 1))) (by positivity)).continuous.aestronglyMeasurable) (integrable_const _)
    (fun n => Filter.Eventually.of_forall fun x => by
      rw [gB_apply, Real.norm_of_nonneg (le_min (by norm_num) (by positivity))]
      exact min_le_left _ _)
    (Filter.Eventually.of_forall fun x => by
      simp only [gB_apply]
      have h1 : Tendsto (fun n : ℕ => |t| * (1 / ((n : ℝ) + 1)) * |x|) atTop (𝓝 (|t| * 0 * |x|)) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul |t|).mul_const |x|
      have h2 := ((continuous_const.min continuous_id : Continuous fun y : ℝ => min (2:ℝ) y).tendsto _).comp h1
      simpa [Function.comp_def] using h2)
  simpa using h

end CONVp

open InterferenceDecision

theorem solution {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ)
    (U R : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ)
    (hU : ConvInLaw w U μ) (hR : ConvInProb w R r) :
    ConvInLaw w (fun N ω => U N ω * R N ω) (μ.map (fun x => x * r)) := by
  classical
  have : IsProbabilityMeasure (μ.map (fun x => x * r)) := Measure.isProbabilityMeasure_map (by fun_prop)
  have hchar : ∀ t, charFun (μ.map (fun x => x * r)) t = charFun μ (r * t) := by
    intro t
    have : (fun x : ℝ => x * r) = (r * ·) := funext fun x => mul_comm x r
    rw [this, charFun_map_mul]
  have hU' := (CONVp.convInLaw_iff_charFun w U hw0 hw1 μ).1 hU
  refine (CONVp.convInLaw_iff_charFun w _ hw0 hw1 _).2 fun t => ?_
  rw [hchar]
  refine CONVp.tendsto_of_close (hU' (r * t)) fun ε hε => ?_
  obtain ⟨n, hn⟩ := ((CONVp.integral_gB_tendsto μ t).eventually
    (gt_mem_nhds (by linarith : (0:ℝ) < ε / 4))).exists
  set c := |t| * (1 / ((n : ℝ) + 1)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hη : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hg := hU (CONVp.gB c hc0)
  have hgev := (Metric.tendsto_nhds.1 hg) (ε / 4) (by linarith)
  filter_upwards [hgev, (hR _ hη).eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε / 8))]
    with N hN1 hN2
  rw [Real.dist_eq] at hN1
  have hsum : ‖∑ ω, (w N ω : ℂ) * Complex.exp (((t * (U N ω * R N ω) : ℝ) : ℂ) * Complex.I) -
      ∑ ω, (w N ω : ℂ) * Complex.exp ((((r * t) * U N ω : ℝ) : ℂ) * Complex.I)‖ ≤
      2 * probOf (w N) (fun ω => 1 / ((n : ℝ) + 1) < |R N ω - r|) +
        ∑ ω, w N ω * CONVp.gB c hc0 (U N ω) := by
    rw [CONVp.probOf_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
    have := CONVp.term_bound2 (w N ω) (hw0 N ω) (t * (U N ω * R N ω)) ((r * t) * U N ω)
      (CONVp.gB c hc0 (U N ω)) (1 / ((n : ℝ) + 1) < |R N ω - r|)
      (le_min (by norm_num) (by positivity)) (fun hP => by
        rw [CONVp.gB_apply]
        refine min_le_min le_rfl ?_
        have : t * (U N ω * R N ω) - r * t * U N ω = t * U N ω * (R N ω - r) := by ring
        rw [this, abs_mul, abs_mul, hc]
        have h1 := not_lt.1 hP
        have h2 : 0 ≤ |t| * |U N ω| := by positivity
        calc |t| * |U N ω| * |R N ω - r| ≤ |t| * |U N ω| * (1 / ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left h1 h2
          _ = _ := by ring)
    refine this.trans (le_of_eq ?_)
    split_ifs <;> ring
  have h3 : ∑ ω, w N ω * CONVp.gB c hc0 (U N ω) < ε / 2 := by
    have := abs_lt.1 hN1; linarith
  linarith
