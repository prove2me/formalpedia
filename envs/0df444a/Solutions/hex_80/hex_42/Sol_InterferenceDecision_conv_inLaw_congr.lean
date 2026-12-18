-- Prove2me | solution 1 for InterferenceDecision.conv_inLaw_congr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:26:25.373596+00:00
-- url     : https://prove2.me/submissions/9a4195e2-9ece-4b81-b693-8e19c0cb3929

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

open InterferenceDecision

theorem solution {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ)
    (U V : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hU : ConvInLaw w U μ) (hUV : ConvInProb w (fun N ω => V N ω - U N ω) 0) :
    ConvInLaw w V μ := by
  rw [CONVp.convInLaw_iff_charFun w U hw0 hw1 μ] at hU
  refine (CONVp.convInLaw_iff_charFun w V hw0 hw1 μ).2 fun t => ?_
  refine CONVp.tendsto_of_close (hU t) fun ε hε => ?_
  have ht : 0 < |t| + 1 := by positivity
  obtain ⟨η, hηdef⟩ : ∃ η, η = ε / (2 * (|t| + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  have htη : |t| * η ≤ ε / 2 := by
    rw [hηdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg t]
  filter_upwards [(hUV η hη).eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε / 4))] with N hN
  have hb := CONVp.sum_exp_diff_le (w N) (hw0 N) (hw1 N) (U N) (V N) t η hη.le
  simp only [sub_zero] at hN
  linarith
