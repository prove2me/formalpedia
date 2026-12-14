-- Prove2me | solution 1 for PGLandscape.ApproxClosure.performance_difference
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-14T15:15:18.801955+00:00
-- url     : https://prove2.me/submissions/e7fb2d0d-6155-4d2c-b503-7b15c05194c8

import Mathlib
import Definitions.hex_91.hex_9b.Def_PGLandscape_Closure_MDP

set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory
namespace PGLandscape.Concentrability

open PGLandscape.Closure

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-! ### Generic bounded-integral helpers -/

/-- Bound on an integral against a probability measure. -/
lemma abs_integral_le {μ : Measure S} [IsProbabilityMeasure μ] {f : S → ℝ} {D : ℝ}
    (hD : ∀ s, |f s| ≤ D) : |∫ s, f s ∂μ| ≤ max D 0 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := max D 0)
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs]; exact (hD s).trans (le_max_left _ _))
  rw [Measure.real_def, measure_univ] at h
  simp only [ENNReal.toReal_one, mul_one] at h
  rwa [Real.norm_eq_abs] at h

/-- Bound on the integral of the norm against a probability measure. -/
lemma integral_norm_le {μ : Measure S} [IsProbabilityMeasure μ] {f : S → ℝ} {D : ℝ}
    (hD : ∀ s, |f s| ≤ D) : ∫ s, ‖f s‖ ∂μ ≤ max D 0 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun s => ‖f s‖) (C := max D 0)
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      rw [Real.norm_eq_abs]
      exact (hD s).trans (le_max_left _ _))
  rw [Measure.real_def, measure_univ] at h
  simp only [ENNReal.toReal_one, mul_one] at h
  rwa [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h

/-! ### Kernels -/

/-- `iterKernel` is a Markov kernel. -/
lemma iterKernel_isMarkov (M : MDP S A) (π : MPolicy S A) (t : ℕ) :
    IsMarkovKernel (iterKernel M π t) := by
  induction t with
  | zero => rw [iterKernel]; infer_instance
  | succ n ih =>
    rw [iterKernel]
    haveI hstep : IsMarkovKernel (stepKernel M π) := by rw [stepKernel]; infer_instance
    haveI := ih
    infer_instance

/-- `ρ` pushed through `t` steps of the chain is a probability measure. -/
lemma bind_iterKernel_isProbability (M : MDP S A) (π : MPolicy S A) (t : ℕ) :
    IsProbabilityMeasure (M.ρ.bind (iterKernel M π t)) := by
  haveI h : IsMarkovKernel (iterKernel M π t) := iterKernel_isMarkov M π t
  exact isProbabilityMeasure_bind (Kernel.aemeasurable _)
    (Filter.Eventually.of_forall fun x => by infer_instance)

/-- `iterKernel (t+1)` at a point is the one-step kernel pushed after `t` steps. -/
lemma iterKernel_succ_apply (M : MDP S A) (π : MPolicy S A) (t : ℕ) (s : S) :
    iterKernel M π (t + 1) s = (iterKernel M π t s).bind (stepKernel M π) := by
  rw [iterKernel, Kernel.comp_apply]

/-- Fubini for a Markov kernel applied to a probability measure (bounded measurable
integrand). -/
lemma integral_bind_kernel {μ : Measure S} [IsProbabilityMeasure μ] (κ : Kernel S S)
    [IsMarkovKernel κ] {f : S → ℝ} (hf : Measurable f) {D : ℝ} (hD : ∀ s, |f s| ≤ D) :
    ∫ s, f s ∂(μ.bind κ) = ∫ s, (∫ s', f s' ∂(κ s)) ∂μ := by
  haveI : Nonempty S := nonempty_of_isProbabilityMeasure μ
  obtain ⟨s₀⟩ := ‹Nonempty S›
  haveI hprob : IsProbabilityMeasure (μ.bind κ) :=
    isProbabilityMeasure_bind (Kernel.aemeasurable κ)
      (Filter.Eventually.of_forall fun x => by infer_instance)
  have hb : ∀ s, |f s| ≤ max D 0 := fun s => (hD s).trans (le_max_left _ _)
  have hInt : Integrable f (μ.bind κ) :=
    Integrable.of_bound hf.aestronglyMeasurable (max D 0)
      (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs]; exact hb s)
  have hcomp : (κ ∘ₖ Kernel.const S μ) s₀ = μ.bind κ := by
    rw [Kernel.comp_apply, Kernel.const_apply]
  calc ∫ s, f s ∂(μ.bind κ)
      = ∫ s, f s ∂((κ ∘ₖ Kernel.const S μ) s₀) := by rw [hcomp]
    _ = ∫ x, ∫ y, f y ∂(κ x) ∂(Kernel.const S μ s₀) := by
        refine Kernel.integral_comp (κ := Kernel.const S μ) (η := κ) (a := s₀) ?_
        rw [hcomp]; exact hInt
    _ = ∫ x, ∫ y, f y ∂(κ x) ∂μ := by rw [Kernel.const_apply]

/-! ### Measurability and bounds for the cost-to-go -/

/-- Measurability of the cost-to-go. -/
lemma measurable_costToGo (M : MDP S A) (π : MPolicy S A) : Measurable (costToGo M π) := by
  have hgm : Measurable fun s : S => M.g (s, π.1 s) :=
    M.g_measurable.comp (measurable_id.prodMk π.2)
  have hterm : ∀ t : ℕ,
      Measurable fun s => M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s) := by
    intro t
    haveI h : IsMarkovKernel (iterKernel M π t) := iterKernel_isMarkov M π t
    haveI : IsSFiniteKernel (iterKernel M π t) := inferInstance
    exact measurable_const.mul (hgm.stronglyMeasurable.integral_kernel).measurable
  exact Measurable.tsum hterm

/-- The `t`-step expected cost at state `s` is bounded by the bound on `g`. -/
lemma abs_iterKernel_integral_le (M : MDP S A) (π : MPolicy S A) {C : ℝ}
    (hC : ∀ p : S × A, |M.g p| ≤ C) (t : ℕ) (s : S) :
    |∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)| ≤ max C 0 := by
  haveI : IsMarkovKernel (iterKernel M π t) := iterKernel_isMarkov M π t
  exact abs_integral_le (μ := iterKernel M π t s) (f := fun s' => M.g (s', π.1 s'))
    (D := C) fun s' => hC (s', π.1 s')

/-- Bound on the cost-to-go. -/
lemma abs_costToGo_le (M : MDP S A) (π : MPolicy S A) {C : ℝ}
    (hC : ∀ p : S × A, |M.g p| ≤ C) (s : S) :
    |costToGo M π s| ≤ max C 0 / (1 - M.γ) := by
  have hC' : ∀ p : S × A, |M.g p| ≤ max C 0 := fun p => (hC p).trans (le_max_left _ _)
  have hγ0 : 0 ≤ M.γ := M.γ_pos.le
  have ha : ∀ t : ℕ, |∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)| ≤ max C 0 :=
    fun t => abs_iterKernel_integral_le M π hC t s
  have hmaj : Summable fun t : ℕ => M.γ ^ t * max C 0 :=
    (summable_geometric_of_lt_one hγ0 M.γ_lt_one).mul_right _
  have hmaj' : Summable fun t : ℕ =>
      M.γ ^ t * |∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)| := by
    refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_) hmaj
    · exact mul_nonneg (pow_nonneg hγ0 t) (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_left (ha t) (pow_nonneg hγ0 t)
  calc |costToGo M π s|
      = |∑' t : ℕ, M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)| := rfl
    _ ≤ ∑' t : ℕ, |M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)| := by
        have h := norm_tsum_le_tsum_norm
          (f := fun t : ℕ => M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s))
          (by simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hγ0] using hmaj')
        simpa only [Real.norm_eq_abs] using h
    _ = ∑' t : ℕ, M.γ ^ t * |∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)| := by
        congr 1 with t
        rw [abs_mul, abs_pow, abs_of_nonneg hγ0]
    _ ≤ ∑' t : ℕ, M.γ ^ t * max C 0 :=
        hmaj'.tsum_le_tsum (fun t => mul_le_mul_of_nonneg_left (ha t) (pow_nonneg hγ0 t)) hmaj
    _ = (1 - M.γ)⁻¹ * max C 0 := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 M.γ_lt_one]
    _ = max C 0 / (1 - M.γ) := by ring

/-! ### Integrability and the occupancy identity -/

/-- Bounded measurable functions are integrable against `occupancy`. -/
lemma integrable_occupancy (M : MDP S A) (π : MPolicy S A) {f : S → ℝ} (hf : Measurable f)
    {D : ℝ} (hD : ∀ s, |f s| ≤ D) : Integrable f (occupancy M π) := by
  have hcpos : ∀ t : ℕ, 0 ≤ (1 - M.γ) * M.γ ^ t := fun t =>
    mul_nonneg (by linarith [M.γ_lt_one]) (pow_nonneg M.γ_pos.le t)
  have hIntEach : ∀ t : ℕ,
      Integrable f (ENNReal.ofReal ((1 - M.γ) * M.γ ^ t) •
        (M.ρ.bind (iterKernel M π t))) := by
    intro t
    haveI : IsProbabilityMeasure (M.ρ.bind (iterKernel M π t)) :=
      bind_iterKernel_isProbability M π t
    have hbase : Integrable f (M.ρ.bind (iterKernel M π t)) :=
      Integrable.of_bound hf.aestronglyMeasurable (max D 0)
        (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs]; exact (hD s).trans (le_max_left _ _))
    exact hbase.smul_measure ENNReal.ofReal_ne_top
  have hSumm : Summable fun t : ℕ =>
      ∫ s, ‖f s‖ ∂(ENNReal.ofReal ((1 - M.γ) * M.γ ^ t) •
        (M.ρ.bind (iterKernel M π t))) := by
    have hterm : ∀ t : ℕ,
        ∫ s, ‖f s‖ ∂(ENNReal.ofReal ((1 - M.γ) * M.γ ^ t) •
          (M.ρ.bind (iterKernel M π t)))
          = ((1 - M.γ) * M.γ ^ t) * ∫ s, ‖f s‖ ∂(M.ρ.bind (iterKernel M π t)) := by
      intro t
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hcpos t), smul_eq_mul]
    simp_rw [hterm]
    have hgeom : Summable fun t : ℕ => M.γ ^ t * max D 0 :=
      (summable_geometric_of_lt_one M.γ_pos.le M.γ_lt_one).mul_right _
    have hgeom2 : Summable fun t : ℕ => (1 - M.γ) * (M.γ ^ t * max D 0) :=
      hgeom.mul_left _
    refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_) hgeom2
    · exact mul_nonneg (hcpos t) (integral_nonneg fun _ => norm_nonneg _)
    · haveI : IsProbabilityMeasure (M.ρ.bind (iterKernel M π t)) :=
        bind_iterKernel_isProbability M π t
      have hle := mul_le_mul_of_nonneg_left
        (integral_norm_le (μ := M.ρ.bind (iterKernel M π t)) (f := f) hD) (hcpos t)
      calc ((1 - M.γ) * M.γ ^ t) * ∫ s, ‖f s‖ ∂(M.ρ.bind (iterKernel M π t))
          ≤ ((1 - M.γ) * M.γ ^ t) * max D 0 := hle
        _ = (1 - M.γ) * (M.γ ^ t * max D 0) := by ring
  unfold occupancy
  exact integrable_sum_measure hIntEach hSumm

/-- The occupancy integral formula, for bounded measurable `f`. -/
lemma occupancy_integral (M : MDP S A) (π : MPolicy S A) {f : S → ℝ} (hf : Measurable f)
    {D : ℝ} (hD : ∀ s, |f s| ≤ D) :
    ∫ s, f s ∂(occupancy M π)
      = (1 - M.γ) * ∑' t : ℕ, M.γ ^ t * ∫ s, f s ∂(M.ρ.bind (iterKernel M π t)) := by
  have hcpos : ∀ t : ℕ, 0 ≤ (1 - M.γ) * M.γ ^ t := fun t =>
    mul_nonneg (by linarith [M.γ_lt_one]) (pow_nonneg M.γ_pos.le t)
  have hInt : Integrable f (occupancy M π) := integrable_occupancy M π hf hD
  rw [occupancy, integral_sum_measure hInt]
  have hterm : ∀ t : ℕ,
      ∫ s, f s ∂(ENNReal.ofReal ((1 - M.γ) * M.γ ^ t) •
        (M.ρ.bind (iterKernel M π t)))
        = ((1 - M.γ) * M.γ ^ t) * ∫ s, f s ∂(M.ρ.bind (iterKernel M π t)) := by
    intro t
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hcpos t), smul_eq_mul]
  simp_rw [hterm]
  rw [← tsum_mul_left]
  congr 1
  ext t
  ring

/-! ### The loss as a series -/

/-- `loss` is the discounted series of expected per-step costs. -/
lemma loss_eq_tsum (M : MDP S A) (π : MPolicy S A) {C : ℝ}
    (hC : ∀ p : S × A, |M.g p| ≤ C) :
    loss M π
      = (1 - M.γ) * ∑' t : ℕ, M.γ ^ t *
          ∫ s, M.g (s, π.1 s) ∂(M.ρ.bind (iterKernel M π t)) := by
  have hgm : Measurable fun s : S => M.g (s, π.1 s) :=
    M.g_measurable.comp (measurable_id.prodMk π.2)
  have hC' : ∀ p : S × A, |M.g p| ≤ max C 0 := fun p => (hC p).trans (le_max_left _ _)
  set A : ℕ → S → ℝ := fun t s => ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s) with hA
  have hAm : ∀ t : ℕ, Measurable (A t) := by
    intro t
    haveI h : IsMarkovKernel (iterKernel M π t) := iterKernel_isMarkov M π t
    haveI : IsSFiniteKernel (iterKernel M π t) := inferInstance
    exact (hgm.stronglyMeasurable.integral_kernel).measurable
  have hAb : ∀ t : ℕ, ∀ s : S, |A t s| ≤ max C 0 := fun t s =>
    abs_iterKernel_integral_le M π hC t s
  -- integrability of the series terms against ρ
  have hFint : ∀ t : ℕ, Integrable (fun s => M.γ ^ t * A t s) M.ρ := by
    intro t
    refine Integrable.of_bound ((measurable_const.mul (hAm t)).aestronglyMeasurable)
      (M.γ ^ t * max C 0) ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg M.γ_pos.le]
    exact mul_le_mul_of_nonneg_left (hAb t s) (pow_nonneg M.γ_pos.le t)
  -- summability of their norm integrals
  have hFsum : Summable fun t : ℕ => ∫ s, ‖M.γ ^ t * A t s‖ ∂M.ρ := by
    have hb : ∀ t : ℕ, ∫ s, ‖M.γ ^ t * A t s‖ ∂M.ρ ≤ M.γ ^ t * max C 0 := by
      intro t
      have h := norm_integral_le_of_norm_le_const (μ := M.ρ)
        (f := fun s => ‖M.γ ^ t * A t s‖) (C := M.γ ^ t * max C 0)
        (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul,
            abs_pow, abs_of_nonneg M.γ_pos.le]
          exact mul_le_mul_of_nonneg_left (hAb t s) (pow_nonneg M.γ_pos.le t))
      rw [Measure.real_def, measure_univ] at h
      simp only [ENNReal.toReal_one, mul_one] at h
      rwa [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h
    have hgeom : Summable fun t : ℕ => M.γ ^ t * max C 0 :=
      (summable_geometric_of_lt_one M.γ_pos.le M.γ_lt_one).mul_right _
    refine Summable.of_nonneg_of_le (fun t => integral_nonneg fun _ => norm_nonneg _)
      (fun t => hb t) hgeom
  have hHas := hasSum_integral_of_summable_integral_norm hFint hFsum
  have hcost : ∫ s, costToGo M π s ∂M.ρ
      = ∑' t : ℕ, ∫ s, M.γ ^ t * A t s ∂M.ρ := hHas.tsum_eq.symm
  rw [loss, hcost]
  congr 1
  have hterm : ∀ t : ℕ, ∫ s, M.γ ^ t * A t s ∂M.ρ
      = M.γ ^ t * ∫ s, M.g (s, π.1 s) ∂(M.ρ.bind (iterKernel M π t)) := by
    intro t
    haveI : IsMarkovKernel (iterKernel M π t) := iterKernel_isMarkov M π t
    rw [integral_const_mul]
    congr 1
    exact (integral_bind_kernel (μ := M.ρ) (κ := iterKernel M π t) hgm
      (fun s => hC' (s, π.1 s))).symm
  simp_rw [hterm]

/-! ### The discounted shift identity -/

/-- The fundamental identity of the performance difference lemma: integrating `T_π J - J` against the
occupancy measure `η_π` gives `loss π - (1-γ)∫J dρ`. -/
lemma gamma_shift (M : MDP S A) (π : MPolicy S A) {J : S → ℝ} (hJm : Measurable J) {D : ℝ}
    (hJD : ∀ s, |J s| ≤ D) :
    M.γ * ∫ s, (∫ s', J s' ∂(stepKernel M π s)) ∂(occupancy M π)
      = ∫ s, J s ∂(occupancy M π) - (1 - M.γ) * ∫ s, J s ∂M.ρ := by
  have hPJm : Measurable fun s : S => ∫ s', J s' ∂(stepKernel M π s) := by
    haveI : IsMarkovKernel (stepKernel M π) := by rw [stepKernel]; infer_instance
    haveI : IsSFiniteKernel (stepKernel M π) := inferInstance
    exact (hJm.stronglyMeasurable.integral_kernel).measurable
  have hPJb : ∀ s : S, |∫ s', J s' ∂(stepKernel M π s)| ≤ max D 0 := by
    intro s
    haveI : IsMarkovKernel (stepKernel M π) := by rw [stepKernel]; infer_instance
    exact abs_integral_le (μ := stepKernel M π s) (f := J) (D := D) hJD
  -- one-step composition, pointwise
  have hstep : ∀ (t : ℕ) (s : S), ∫ s', J s' ∂(iterKernel M π (t+1) s)
      = ∫ s', (∫ s'', J s'' ∂(stepKernel M π s')) ∂(iterKernel M π t s) := by
    intro t s
    haveI hk : IsMarkovKernel (iterKernel M π t) := iterKernel_isMarkov M π t
    haveI hsk : IsMarkovKernel (stepKernel M π) := by rw [stepKernel]; infer_instance
    haveI : IsProbabilityMeasure ((stepKernel M π ∘ₖ iterKernel M π t) s) := by
      haveI : IsMarkovKernel (stepKernel M π ∘ₖ iterKernel M π t) := inferInstance
      infer_instance
    have hInt : Integrable J ((stepKernel M π ∘ₖ iterKernel M π t) s) :=
      Integrable.of_bound hJm.aestronglyMeasurable (max D 0)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact (hJD x).trans (le_max_left _ _))
    have h := Kernel.integral_comp (κ := iterKernel M π t) (η := stepKernel M π) (a := s) hInt
    simpa [iterKernel] using h
  -- the pushed-forward measures satisfy the recurrence
  have hA : ∀ t : ℕ,
      ∫ s, (∫ s', J s' ∂(stepKernel M π s)) ∂(M.ρ.bind (iterKernel M π t))
        = ∫ s, J s ∂(M.ρ.bind (iterKernel M π (t+1))) := by
    intro t
    haveI ht : IsProbabilityMeasure (M.ρ.bind (iterKernel M π t)) :=
      bind_iterKernel_isProbability M π t
    haveI hsk : IsMarkovKernel (stepKernel M π) := by rw [stepKernel]; infer_instance
    have hb : M.ρ.bind (iterKernel M π (t+1))
        = (M.ρ.bind (iterKernel M π t)).bind (stepKernel M π) := by
      change M.ρ.bind (stepKernel M π ∘ₖ iterKernel M π t)
        = (M.ρ.bind (iterKernel M π t)).bind (stepKernel M π)
      have hfun : (stepKernel M π ∘ₖ iterKernel M π t)
          = fun a => (iterKernel M π t a).bind (stepKernel M π) := by
        funext a
        rw [Kernel.comp_apply]
      rw [hfun]
      exact (Measure.bind_bind (Kernel.aemeasurable _) (Kernel.aemeasurable _)).symm
    rw [hb, integral_bind_kernel (μ := M.ρ.bind (iterKernel M π t)) (κ := stepKernel M π) hJm hJD]
  -- summability of the `J`-moments
  have hIle : ∀ t : ℕ, |∫ s, J s ∂(M.ρ.bind (iterKernel M π t))| ≤ max D 0 := by
    intro t
    haveI : IsProbabilityMeasure (M.ρ.bind (iterKernel M π t)) :=
      bind_iterKernel_isProbability M π t
    exact abs_integral_le (μ := M.ρ.bind (iterKernel M π t)) (f := J) (D := D) hJD
  have hsum : Summable fun t : ℕ => M.γ ^ t * ∫ s, J s ∂(M.ρ.bind (iterKernel M π t)) := by
    refine Summable.of_norm_bounded
      (g := fun t : ℕ => M.γ ^ t * max D 0)
      ((summable_geometric_of_lt_one M.γ_pos.le M.γ_lt_one).mul_right _) (fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg M.γ_pos.le]
    exact mul_le_mul_of_nonneg_left (hIle t) (pow_nonneg M.γ_pos.le t)
  have hν0 : ∫ s, J s ∂(M.ρ.bind (iterKernel M π 0)) = ∫ s, J s ∂M.ρ := by
    haveI hk : IsMarkovKernel (iterKernel M π 0) := iterKernel_isMarkov M π 0
    rw [integral_bind_kernel (μ := M.ρ) (κ := iterKernel M π 0) hJm hJD]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    change (∫ s', J s' ∂(Kernel.id s)) = J s
    rw [Kernel.id_apply, integral_dirac' J s hJm.stronglyMeasurable]
  have hsplit : ∑' t : ℕ, M.γ ^ t * ∫ s, J s ∂(M.ρ.bind (iterKernel M π t))
      = (∫ s, J s ∂M.ρ)
        + ∑' t : ℕ, M.γ ^ (t+1) * ∫ s, J s ∂(M.ρ.bind (iterKernel M π (t+1))) := by
    have h := hsum.tsum_eq_zero_add
    simpa [pow_zero, one_mul, hν0] using h
  have hshift : ∑' t : ℕ, M.γ ^ (t+1) * ∫ s, J s ∂(M.ρ.bind (iterKernel M π (t+1)))
      = (∑' t : ℕ, M.γ ^ t * ∫ s, J s ∂(M.ρ.bind (iterKernel M π t)))
        - ∫ s, J s ∂M.ρ := by
    rw [hsplit]; ring
  calc M.γ * ∫ s, (∫ s', J s' ∂(stepKernel M π s)) ∂(occupancy M π)
      = M.γ * ((1 - M.γ) * ∑' t : ℕ, M.γ ^ t *
          ∫ s, (∫ s', J s' ∂(stepKernel M π s)) ∂(M.ρ.bind (iterKernel M π t))) := by
        rw [occupancy_integral M π hPJm hPJb]
    _ = (1 - M.γ) * (M.γ * ∑' t : ℕ, M.γ ^ t *
          ∫ s, (∫ s', J s' ∂(stepKernel M π s)) ∂(M.ρ.bind (iterKernel M π t))) := by
        ring
    _ = (1 - M.γ) * (M.γ * ∑' t : ℕ, M.γ ^ t *
          ∫ s, J s ∂(M.ρ.bind (iterKernel M π (t+1)))) := by
        have hsum_eq : ∑' t : ℕ, M.γ ^ t *
            ∫ s, (∫ s', J s' ∂(stepKernel M π s)) ∂(M.ρ.bind (iterKernel M π t))
            = ∑' t : ℕ, M.γ ^ t * ∫ s, J s ∂(M.ρ.bind (iterKernel M π (t+1))) :=
          tsum_congr fun t => by rw [hA t]
        rw [hsum_eq]
    _ = (1 - M.γ) * ((∑' t : ℕ, M.γ ^ t * ∫ s, J s ∂(M.ρ.bind (iterKernel M π t)))
          - ∫ s, J s ∂M.ρ) := by
        have hγS : M.γ * (∑' t : ℕ, M.γ ^ t * ∫ s, J s ∂(M.ρ.bind (iterKernel M π (t+1))))
            = ∑' t : ℕ, M.γ ^ (t+1) * ∫ s, J s ∂(M.ρ.bind (iterKernel M π (t+1))) := by
          rw [← tsum_mul_left]
          congr 1 with t
          ring
        rw [hγS, hshift]
    _ = (1 - M.γ) * (∑' t : ℕ, M.γ ^ t * ∫ s, J s ∂(M.ρ.bind (iterKernel M π t)))
          - (1 - M.γ) * ∫ s, J s ∂M.ρ := by
        ring
    _ = ∫ s, J s ∂(occupancy M π) - (1 - M.γ) * ∫ s, J s ∂M.ρ := by
        rw [occupancy_integral M π hJm hJD]

/-! ### The performance difference lemma -/

theorem performance_difference (M : MDP S A) (π πbar : MPolicy S A) :
    loss M π - loss M πbar =
      ∫ s, (bellmanPi M π.1 (costToGo M πbar) s - costToGo M πbar s) ∂(occupancy M π) := by
  obtain ⟨C, hC⟩ := M.g_bounded
  have hJm : Measurable (costToGo M πbar) := measurable_costToGo M πbar
  have hJb : ∀ s, |costToGo M πbar s| ≤ max C 0 / (1 - M.γ) := abs_costToGo_le M πbar hC
  have hgπm : Measurable fun s : S => M.g (s, π.1 s) :=
    M.g_measurable.comp (measurable_id.prodMk π.2)
  have hgπb : ∀ s : S, |M.g (s, π.1 s)| ≤ max C 0 := fun s =>
    (hC (s, π.1 s)).trans (le_max_left _ _)
  have hPJm : Measurable fun s : S => ∫ s', costToGo M πbar s' ∂(stepKernel M π s) := by
    haveI : IsMarkovKernel (stepKernel M π) := by rw [stepKernel]; infer_instance
    haveI : IsSFiniteKernel (stepKernel M π) := inferInstance
    exact (hJm.stronglyMeasurable.integral_kernel).measurable
  have hPJb : ∀ s : S, |∫ s', costToGo M πbar s' ∂(stepKernel M π s)|
      ≤ max C 0 / (1 - M.γ) := by
    intro s
    haveI : IsMarkovKernel (stepKernel M π) := by rw [stepKernel]; infer_instance
    have h := abs_integral_le (μ := stepKernel M π s) (f := costToGo M πbar) hJb
    rwa [max_eq_left (div_nonneg (le_max_right _ _) (by linarith [M.γ_lt_one]))] at h
  have hfun : (fun s => bellmanPi M π.1 (costToGo M πbar) s)
      = fun s => M.g (s, π.1 s) + M.γ * ∫ s', costToGo M πbar s' ∂(stepKernel M π s) := by
    funext s
    simp only [bellmanPi, stepKernel, Kernel.comap_apply]
  have hIntPJ : Integrable (fun s => ∫ s', costToGo M πbar s' ∂(stepKernel M π s))
      (occupancy M π) := integrable_occupancy M π hPJm hPJb
  have hIntB : Integrable (fun s => bellmanPi M π.1 (costToGo M πbar) s) (occupancy M π) := by
    rw [hfun]
    exact (integrable_occupancy M π hgπm hgπb).add (hIntPJ.const_mul M.γ)
  have hbell : ∫ s, bellmanPi M π.1 (costToGo M πbar) s ∂(occupancy M π)
      = ∫ s, M.g (s, π.1 s) ∂(occupancy M π)
        + M.γ * ∫ s, (∫ s', costToGo M πbar s' ∂(stepKernel M π s)) ∂(occupancy M π) := by
    rw [hfun, integral_add (integrable_occupancy M π hgπm hgπb) (hIntPJ.const_mul M.γ),
      integral_const_mul]
  have hgloss : loss M π = ∫ s, M.g (s, π.1 s) ∂(occupancy M π) :=
    (loss_eq_tsum M π hC).trans (occupancy_integral M π hgπm hgπb).symm
  have hlossbar : loss M πbar = (1 - M.γ) * ∫ s, costToGo M πbar s ∂M.ρ := rfl
  have hshift := gamma_shift M π hJm hJb
  rw [integral_sub hIntB (integrable_occupancy M π hJm hJb), hbell, ← hgloss, hshift,
    ← hlossbar]
  ring

end PGLandscape.Concentrability

open MeasureTheory ProbabilityTheory

/-- (29), App. D.1, p. 39: `ℓ(π) − ℓ(π̄) = ∫ [T_π J_π̄ − J_π̄] dη_π`. -/
theorem solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : PGLandscape.Closure.MDP S A) (π πbar : PGLandscape.Closure.MPolicy S A)
    (hπ : PGLandscape.Closure.IsFeasible M π) (hπbar : PGLandscape.Closure.IsFeasible M πbar) :
    PGLandscape.Closure.loss M π - PGLandscape.Closure.loss M πbar =
      ∫ s, (PGLandscape.Closure.bellmanPi M π.1 (PGLandscape.Closure.costToGo M πbar) s -
        PGLandscape.Closure.costToGo M πbar s) ∂(PGLandscape.Closure.occupancy M π) :=
  PGLandscape.Concentrability.performance_difference M π πbar