-- Prove2me | solution 1 for PGLandscape.Concentrability.sup_norm_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-14T16:08:38.439847+00:00
-- url     : https://prove2.me/submissions/38f147db-adf3-4b1a-bedd-86ce2d735ef6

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

/-! ### The Bellman fixed point and `bellmanOpt ≤ bellmanPi` -/

/-- The `t`-step kernel followed by one step is the `(t+1)`-step kernel. -/
lemma iterKernel_comp_stepKernel (M : MDP S A) (π : MPolicy S A) (t : ℕ) :
    iterKernel M π t ∘ₖ stepKernel M π = iterKernel M π (t + 1) := by
  induction t with
  | zero =>
    change Kernel.id ∘ₖ stepKernel M π = stepKernel M π ∘ₖ Kernel.id
    rw [Kernel.id_comp, Kernel.comp_id]
  | succ n ih =>
    change (stepKernel M π ∘ₖ iterKernel M π n) ∘ₖ stepKernel M π
      = stepKernel M π ∘ₖ iterKernel M π (n + 1)
    rw [Kernel.comp_assoc, ih]

/-- `(stepKernel s).bind (iterKernel t) = iterKernel (t+1) s`. -/
lemma stepKernel_bind_iterKernel (M : MDP S A) (π : MPolicy S A) (t : ℕ) (s : S) :
    (stepKernel M π s).bind (iterKernel M π t) = iterKernel M π (t + 1) s := by
  rw [← Kernel.comp_apply, iterKernel_comp_stepKernel]

/-- The Bellman fixed point: `J_π = T_π J_π`. -/
lemma costToGo_bellmanPi (M : MDP S A) (π : MPolicy S A) {C : ℝ}
    (hC : ∀ p : S × A, |M.g p| ≤ C) (s : S) :
    bellmanPi M π.1 (costToGo M π) s = costToGo M π s := by
  have hgm : Measurable fun x : S => M.g (x, π.1 x) :=
    M.g_measurable.comp (measurable_id.prodMk π.2)
  have hC' : ∀ p : S × A, |M.g p| ≤ max C 0 := fun p => (hC p).trans (le_max_left _ _)
  set A : ℕ → S → ℝ := fun t x => ∫ y, M.g (y, π.1 y) ∂(iterKernel M π t x) with hA
  have hAm : ∀ t : ℕ, Measurable (A t) := by
    intro t
    change Measurable fun x => ∫ y, M.g (y, π.1 y) ∂(iterKernel M π t x)
    haveI h : IsMarkovKernel (iterKernel M π t) := iterKernel_isMarkov M π t
    haveI : IsSFiniteKernel (iterKernel M π t) := inferInstance
    exact (hgm.stronglyMeasurable.integral_kernel).measurable
  have hAb : ∀ (t : ℕ) (x : S), |A t x| ≤ max C 0 := by
    intro t x
    change |∫ y, M.g (y, π.1 y) ∂(iterKernel M π t x)| ≤ max C 0
    exact abs_iterKernel_integral_le M π hC t x
  haveI hprob : IsProbabilityMeasure (stepKernel M π s) := by
    haveI : IsMarkovKernel (stepKernel M π) := by rw [stepKernel]; infer_instance
    infer_instance
  have hFint : ∀ t : ℕ, Integrable (fun x => M.γ ^ t * A t x) (stepKernel M π s) := by
    intro t
    refine Integrable.of_bound ((measurable_const.mul (hAm t)).aestronglyMeasurable)
      (M.γ ^ t * max C 0) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg M.γ_pos.le]
    exact mul_le_mul_of_nonneg_left (hAb t x) (pow_nonneg M.γ_pos.le t)
  have hFsum : Summable fun t : ℕ => ∫ x, ‖M.γ ^ t * A t x‖ ∂(stepKernel M π s) := by
    have hb : ∀ t : ℕ, ∫ x, ‖M.γ ^ t * A t x‖ ∂(stepKernel M π s) ≤ M.γ ^ t * max C 0 := by
      intro t
      have h := norm_integral_le_of_norm_le_const (μ := stepKernel M π s)
        (f := fun x => ‖M.γ ^ t * A t x‖) (C := M.γ ^ t * max C 0)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul,
            abs_pow, abs_of_nonneg M.γ_pos.le]
          exact mul_le_mul_of_nonneg_left (hAb t x) (pow_nonneg M.γ_pos.le t))
      rw [Measure.real_def, measure_univ] at h
      simp only [ENNReal.toReal_one, mul_one] at h
      rwa [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h
    have hgeom : Summable fun t : ℕ => M.γ ^ t * max C 0 :=
      (summable_geometric_of_lt_one M.γ_pos.le M.γ_lt_one).mul_right _
    exact Summable.of_nonneg_of_le (fun t => integral_nonneg fun _ => norm_nonneg _) hb hgeom
  have hHas := hasSum_integral_of_summable_integral_norm hFint hFsum
  have hIntCost : ∫ x, (∑' t : ℕ, M.γ ^ t * A t x) ∂(stepKernel M π s)
      = ∑' t : ℕ, M.γ ^ t * ∫ x, A t x ∂(stepKernel M π s) := by
    rw [← hHas.tsum_eq]
    congr 1 with t
    rw [integral_const_mul]
  -- one more step
  have hAt : ∀ t : ℕ, ∫ x, A t x ∂(stepKernel M π s) = A (t+1) s := by
    intro t
    haveI hk : IsMarkovKernel (iterKernel M π t) := iterKernel_isMarkov M π t
    have hbr := (integral_bind_kernel (μ := stepKernel M π s) (κ := iterKernel M π t) hgm
      (fun x => hC' (x, π.1 x))).symm
    rw [stepKernel_bind_iterKernel] at hbr
    simpa only [hA] using hbr
  have hcost2 : ∫ x, costToGo M π x ∂(stepKernel M π s)
      = ∑' t : ℕ, M.γ ^ t * A (t+1) s := by
    change ∫ x, (∑' t : ℕ, M.γ ^ t * A t x) ∂(stepKernel M π s) = _
    rw [hIntCost]
    congr 1 with t
    rw [hAt t]
  -- initial term and the shift
  have hA0 : A 0 s = M.g (s, π.1 s) := by
    have hk : iterKernel M π 0 = Kernel.id := rfl
    simp only [hA, hk, Kernel.id_apply]
    exact integral_dirac' _ _ hgm.stronglyMeasurable
  have hsum : Summable fun t : ℕ => M.γ ^ t * A t s := by
    refine Summable.of_norm_bounded
      (g := fun t : ℕ => M.γ ^ t * max C 0)
      ((summable_geometric_of_lt_one M.γ_pos.le M.γ_lt_one).mul_right _) (fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg M.γ_pos.le]
    exact mul_le_mul_of_nonneg_left (hAb t s) (pow_nonneg M.γ_pos.le t)
  have hshift : ∑' t : ℕ, M.γ ^ (t+1) * A (t+1) s
      = M.γ * ∑' t : ℕ, M.γ ^ t * A (t+1) s := by
    rw [← tsum_mul_left]
    congr 1 with t
    ring
  have hsplit : ∑' t : ℕ, M.γ ^ t * A t s
      = A 0 s + M.γ * ∑' t : ℕ, M.γ ^ t * A (t+1) s := by
    have h := hsum.tsum_eq_zero_add
    rw [hshift] at h
    simpa only [pow_zero, one_mul] using h
  have hcs : costToGo M π s = ∑' t : ℕ, M.γ ^ t * A t s := rfl
  change M.g (s, π.1 s) + M.γ * ∫ x, costToGo M π x ∂(stepKernel M π s) = costToGo M π s
  rw [hcost2, hcs, hsplit, hA0]

/-- `TJ ⪯ T_π J` for any bounded `J`. -/
lemma bellmanOpt_le_bellmanPi (M : MDP S A) (π : MPolicy S A) (hπ : IsFeasible M π)
    (J : S → ℝ) {Cg CJ : ℝ} (hCg : ∀ p : S × A, |M.g p| ≤ Cg)
    (hCJ : ∀ x : S, |J x| ≤ CJ) (s : S) :
    bellmanOpt M J s ≤ bellmanPi M π.1 J s := by
  have hCg' : ∀ p : S × A, |M.g p| ≤ max Cg 0 := fun p => (hCg p).trans (le_max_left _ _)
  have hbdd : BddBelow (Set.range fun a : M.As s =>
      M.g (s, a.1) + M.γ * ∫ s', J s' ∂(M.P (s, a.1))) := by
    refine ⟨-(max Cg 0 + M.γ * max CJ 0), ?_⟩
    rintro y ⟨a, rfl⟩
    have h1 : -max Cg 0 ≤ M.g (s, a.1) := (abs_le.mp (hCg' (s, a.1))).1
    haveI : IsProbabilityMeasure (M.P (s, a.1)) := by
      haveI : IsMarkovKernel M.P := M.P_markov
      infer_instance
    have h2 : -max CJ 0 ≤ ∫ s', J s' ∂(M.P (s, a.1)) := by
      have h := abs_integral_le (μ := M.P (s, a.1)) (f := J) (D := CJ) hCJ
      linarith [(abs_le.mp h).1]
    have h3 := mul_le_mul_of_nonneg_left h2 M.γ_pos.le
    linarith
  have h := ciInf_le hbdd ⟨π.1 s, hπ s⟩
  simpa [bellmanOpt, bellmanPi] using h

/-- `T J_π ⪯ J_π`. -/
lemma bellmanOpt_costToGo_le (M : MDP S A) (π : MPolicy S A) (hπ : IsFeasible M π) {C : ℝ}
    (hC : ∀ p : S × A, |M.g p| ≤ C) (s : S) :
    bellmanOpt M (costToGo M π) s ≤ costToGo M π s := by
  have hJb : ∀ x : S, |costToGo M π x| ≤ max C 0 / (1 - M.γ) :=
    fun x => abs_costToGo_le M π hC x
  have h1 := bellmanOpt_le_bellmanPi M π hπ (costToGo M π) hC hJb s
  rwa [costToGo_bellmanPi M π hC s] at h1

/-! ### The Bellman error bound on the policy gap -/

/-- Measurability of `T_π J` for measurable `J`. -/
lemma measurable_bellmanPi (M : MDP S A) (π : MPolicy S A) {J : S → ℝ} (hJm : Measurable J) :
    Measurable fun s => bellmanPi M π.1 J s := by
  have hgm : Measurable fun s : S => M.g (s, π.1 s) :=
    M.g_measurable.comp (measurable_id.prodMk π.2)
  have hkm : Measurable fun s : S => ∫ s', J s' ∂(stepKernel M π s) := by
    haveI : IsMarkovKernel (stepKernel M π) := by rw [stepKernel]; infer_instance
    haveI : IsSFiniteKernel (stepKernel M π) := inferInstance
    exact (hJm.stronglyMeasurable.integral_kernel).measurable
  have hfun : (fun s => bellmanPi M π.1 J s)
      = fun s => M.g (s, π.1 s) + M.γ * ∫ s', J s' ∂(stepKernel M π s) := by
    funext s
    simp only [bellmanPi, stepKernel, Kernel.comap_apply]
  rw [hfun]
  exact hgm.add (measurable_const.mul hkm)

/-- A bound on `T_π J`. -/
lemma abs_bellmanPi_le (M : MDP S A) (π : MPolicy S A) {J : S → ℝ} {Cg CJ : ℝ}
    (hCg : ∀ p : S × A, |M.g p| ≤ Cg) (hJb : ∀ s, |J s| ≤ CJ) (s : S) :
    |bellmanPi M π.1 J s| ≤ max Cg 0 + M.γ * max CJ 0 := by
  have h1 : |M.g (s, π.1 s)| ≤ max Cg 0 := (hCg _).trans (le_max_left _ _)
  have h2 : |∫ s', J s' ∂(M.P (s, π.1 s))| ≤ max CJ 0 := by
    haveI : IsProbabilityMeasure (M.P (s, π.1 s)) := by
      haveI : IsMarkovKernel M.P := M.P_markov
      infer_instance
    exact abs_integral_le (μ := M.P (s, π.1 s)) (f := J) (D := CJ) hJb
  have h3 : |M.γ * ∫ s', J s' ∂(M.P (s, π.1 s))| ≤ M.γ * max CJ 0 := by
    rw [abs_mul, abs_of_nonneg M.γ_pos.le]
    exact mul_le_mul_of_nonneg_left h2 M.γ_pos.le
  have h4 : |M.g (s, π.1 s) + M.γ * ∫ s', J s' ∂(M.P (s, π.1 s))|
      ≤ |M.g (s, π.1 s)| + |M.γ * ∫ s', J s' ∂(M.P (s, π.1 s))| := abs_add_le _ _
  change |M.g (s, π.1 s) + M.γ * ∫ s', J s' ∂(M.P (s, π.1 s))| ≤ max Cg 0 + M.γ * max CJ 0
  linarith

/-- `T_π J` is integrable against any occupancy measure. -/
lemma integrable_bellmanPi_occupancy (M : MDP S A) (π0 π : MPolicy S A) {J : S → ℝ}
    (hJm : Measurable J) {Cg CJ : ℝ} (hCg : ∀ p : S × A, |M.g p| ≤ Cg)
    (hJb : ∀ s, |J s| ≤ CJ) :
    Integrable (fun s => bellmanPi M π.1 J s) (occupancy M π0) :=
  integrable_occupancy M π0 (measurable_bellmanPi M π hJm)
    (fun s => abs_bellmanPi_le M π hCg hJb s)

/-- Under Assumption 2 the Bellman optimum is attained by a measurable policy. -/
lemma exists_bellmanOpt_eq (M : MDP S A) (hA2 : Assumption2 M) {J : S → ℝ}
    (hJm : Measurable J) {Cg CJ : ℝ} (hCg : ∀ p : S × A, |M.g p| ≤ Cg)
    (hJb : ∀ s, |J s| ≤ CJ) :
    ∃ π : MPolicy S A, IsFeasible M π ∧ ∀ s, bellmanOpt M J s = bellmanPi M π.1 J s := by
  obtain ⟨π, hπ, hmin⟩ := hA2 J hJm ⟨CJ, hJb⟩
  refine ⟨π, hπ, fun s => le_antisymm ?_ ?_⟩
  · exact bellmanOpt_le_bellmanPi M π hπ J hCg hJb s
  · obtain ⟨a0, ha0⟩ := M.As_nonempty s
    haveI : Nonempty (M.As s) := ⟨⟨a0, ha0⟩⟩
    exact le_ciInf fun a => hmin s a.1 a.2

/-- App. D.3, proof of Theorem 4(b): `(1−γ)∫(J_π − J*)dρ ≤ ∫(J_π − TJ_π)dη_{π*}`. -/
theorem gap_le_bellman_error_occupancy (M : MDP S A) (πstar : MPolicy S A)
    (hopt : IsOptimal M πstar) (hA2 : Assumption2 M) (π : MPolicy S A) (hπ : IsFeasible M π) :
    (1 - M.γ) * ∫ s, (costToGo M π s - costToGo M πstar s) ∂M.ρ ≤
      ∫ s, (costToGo M π s - bellmanOpt M (costToGo M π) s) ∂(occupancy M πstar) := by
  obtain ⟨C, hC⟩ := M.g_bounded
  have hCh : ∀ p : S × A, |M.g p| ≤ max C 0 := fun p => (hC p).trans (le_max_left _ _)
  have hD : ∀ s, |costToGo M π s| ≤ max C 0 / (1 - M.γ) := fun s => abs_costToGo_le M π hC s
  have hDs : ∀ s, |costToGo M πstar s| ≤ max C 0 / (1 - M.γ) :=
    fun s => abs_costToGo_le M πstar hC s
  have hJm : Measurable (costToGo M π) := measurable_costToGo M π
  have hJsm : Measurable (costToGo M πstar) := measurable_costToGo M πstar
  -- integrability against the occupancy of `πstar`
  have hIntJ : Integrable (costToGo M π) (occupancy M πstar) :=
    integrable_occupancy M πstar hJm hD
  have hIntT : Integrable (fun s => bellmanPi M πstar.1 (costToGo M π) s)
      (occupancy M πstar) :=
    integrable_bellmanPi_occupancy M πstar πstar hJm hCh hD
  have hIntOpt : Integrable (fun s => bellmanOpt M (costToGo M π) s)
      (occupancy M πstar) := by
    obtain ⟨πhat, -, heq⟩ := exists_bellmanOpt_eq M hA2 hJm hCh hD
    rw [show (fun s => bellmanOpt M (costToGo M π) s)
        = fun s => bellmanPi M πhat.1 (costToGo M π) s from funext heq]
    exact integrable_bellmanPi_occupancy M πstar πhat hJm hCh hD
  have hIntR : Integrable (fun s => costToGo M π s - bellmanOpt M (costToGo M π) s)
      (occupancy M πstar) := hIntJ.sub hIntOpt
  -- integrability against `ρ`
  haveI : IsProbabilityMeasure M.ρ := M.ρ_prob
  have hIρ : Integrable (costToGo M π) M.ρ :=
    Integrable.of_bound hJm.aestronglyMeasurable (max (max C 0 / (1 - M.γ)) 0)
      (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs]; exact (hD s).trans (le_max_left _ _))
  have hIρs : Integrable (costToGo M πstar) M.ρ :=
    Integrable.of_bound hJsm.aestronglyMeasurable (max (max C 0 / (1 - M.γ)) 0)
      (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs]; exact (hDs s).trans (le_max_left _ _))
  -- the value difference is the discounted integral of the value difference
  have hloss : loss M π - loss M πstar
      = (1 - M.γ) * ∫ s, (costToGo M π s - costToGo M πstar s) ∂M.ρ := by
    simp only [loss]
    rw [integral_sub hIρ hIρs, mul_sub]
  -- performance difference for the pair `(πstar, π)`
  have hEq : loss M π - loss M πstar
      = ∫ s, (costToGo M π s - bellmanPi M πstar.1 (costToGo M π) s)
          ∂(occupancy M πstar) := by
    have h1 : loss M π - loss M πstar = -(loss M πstar - loss M π) := by ring
    rw [h1, performance_difference M πstar π, integral_sub hIntT hIntJ, neg_sub,
      ← integral_sub hIntJ hIntT]
  -- pointwise Bellman inequality, integrated
  have hmono : ∫ s, (costToGo M π s - bellmanPi M πstar.1 (costToGo M π) s)
        ∂(occupancy M πstar)
      ≤ ∫ s, (costToGo M π s - bellmanOpt M (costToGo M π) s)
        ∂(occupancy M πstar) := by
    refine integral_mono (hIntJ.sub hIntT) hIntR ?_
    intro s
    have h := bellmanOpt_le_bellmanPi M πstar hopt.1 (costToGo M π) hC hD s
    linarith
  calc (1 - M.γ) * ∫ s, (costToGo M π s - costToGo M πstar s) ∂M.ρ
      = loss M π - loss M πstar := hloss.symm
    _ = ∫ s, (costToGo M π s - bellmanPi M πstar.1 (costToGo M π) s)
          ∂(occupancy M πstar) := hEq
    _ ≤ ∫ s, (costToGo M π s - bellmanOpt M (costToGo M π) s)
          ∂(occupancy M πstar) := hmono

/-! ### Iterates of the Bellman operator and the optimality equation -/

/-- Iterates of `T_π`. -/
noncomputable def bellmanIter (M : MDP S A) (π : MPolicy S A) : ℕ → (S → ℝ) → (S → ℝ)
  | 0 => fun J => J
  | n + 1 => fun J => bellmanPi M π.1 (bellmanIter M π n J)

lemma measurable_bellmanIter (M : MDP S A) (π : MPolicy S A) {J : S → ℝ}
    (hJm : Measurable J) : ∀ n : ℕ, Measurable (bellmanIter M π n J) := by
  intro n
  induction n with
  | zero => exact hJm
  | succ n ih =>
    change Measurable (bellmanPi M π.1 (bellmanIter M π n J))
    exact measurable_bellmanPi M π ih

/-- A uniform bound on the iterates. -/
lemma abs_bellmanIter_le (M : MDP S A) (π : MPolicy S A) {J : S → ℝ} {Cg B : ℝ}
    (hJ : ∀ s, |J s| ≤ B) (hCg : ∀ p : S × A, |M.g p| ≤ Cg)
    (hB0 : 0 ≤ B) (hB : max Cg 0 + M.γ * B ≤ B) :
    ∀ (n : ℕ) (s : S), |bellmanIter M π n J s| ≤ B := by
  intro n
  induction n with
  | zero => intro s; exact hJ s
  | succ n ih =>
    intro s
    change |bellmanPi M π.1 (bellmanIter M π n J) s| ≤ B
    have hb := abs_bellmanPi_le M π (fun p => (hCg p).trans (le_max_left Cg 0)) ih s
    rw [max_eq_left (le_max_right _ _), max_eq_left hB0] at hb
    exact hb.trans hB

/-- The `γ^n` contraction estimate for the iterates. -/
lemma abs_bellmanIter_sub_le (M : MDP S A) (π : MPolicy S A) {J J' : S → ℝ} {D Cg B : ℝ}
    (hD : ∀ s, |J s - J' s| ≤ D) (hJm : Measurable J) (hJ'm : Measurable J')
    (hJ : ∀ s, |J s| ≤ B) (hJ' : ∀ s, |J' s| ≤ B) (hCg : ∀ p : S × A, |M.g p| ≤ Cg)
    (hB0 : 0 ≤ B) (hB : max Cg 0 + M.γ * B ≤ B) :
    ∀ (n : ℕ) (s : S), |bellmanIter M π n J s - bellmanIter M π n J' s| ≤ M.γ ^ n * max D 0 := by
  intro n
  induction n with
  | zero =>
    intro s
    rw [pow_zero, one_mul]
    exact (hD s).trans (le_max_left D 0)
  | succ n ih =>
    intro s
    haveI hprob : IsProbabilityMeasure (M.P (s, π.1 s)) := by
      haveI : IsMarkovKernel M.P := M.P_markov
      infer_instance
    have hIn : Integrable (bellmanIter M π n J) (M.P (s, π.1 s)) :=
      Integrable.of_bound (measurable_bellmanIter M π hJm n).aestronglyMeasurable _
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          exact (abs_bellmanIter_le M π hJ hCg hB0 hB n x).trans (le_max_left B 0))
    have hIn' : Integrable (bellmanIter M π n J') (M.P (s, π.1 s)) :=
      Integrable.of_bound (measurable_bellmanIter M π hJ'm n).aestronglyMeasurable _
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          exact (abs_bellmanIter_le M π hJ' hCg hB0 hB n x).trans (le_max_left B 0))
    have h1 : bellmanIter M π (n + 1) J s - bellmanIter M π (n + 1) J' s
        = M.γ * ∫ x, (bellmanIter M π n J x - bellmanIter M π n J' x) ∂(M.P (s, π.1 s)) := by
      simp only [bellmanIter, bellmanPi]
      rw [integral_sub hIn hIn']
      ring
    rw [h1, abs_mul, abs_of_nonneg M.γ_pos.le]
    have h2 : |∫ x, (bellmanIter M π n J x - bellmanIter M π n J' x) ∂(M.P (s, π.1 s))|
        ≤ M.γ ^ n * max D 0 := by
      have h := abs_integral_le (μ := M.P (s, π.1 s))
        (f := fun x => bellmanIter M π n J x - bellmanIter M π n J' x) (D := M.γ ^ n * max D 0) ih
      rwa [max_eq_left (mul_nonneg (pow_nonneg M.γ_pos.le n) (le_max_right _ _))] at h
    calc M.γ * |∫ x, (bellmanIter M π n J x - bellmanIter M π n J' x) ∂(M.P (s, π.1 s))|
        ≤ M.γ * (M.γ ^ n * max D 0) := mul_le_mul_of_nonneg_left h2 M.γ_pos.le
      _ = M.γ ^ (n + 1) * max D 0 := by rw [pow_succ]; ring

/-- Monotonicity of `T_π`. -/
lemma bellmanPi_mono (M : MDP S A) (π : MPolicy S A) {J J' : S → ℝ} (h : ∀ s, J s ≤ J' s)
    {CJ CJ' : ℝ} (hJb : ∀ s, |J s| ≤ CJ) (hJ'b : ∀ s, |J' s| ≤ CJ')
    (hJm : Measurable J) (hJ'm : Measurable J') (s : S) :
    bellmanPi M π.1 J s ≤ bellmanPi M π.1 J' s := by
  haveI hprob : IsProbabilityMeasure (M.P (s, π.1 s)) := by
    haveI : IsMarkovKernel M.P := M.P_markov
    infer_instance
  have hIn : Integrable J (M.P (s, π.1 s)) :=
    Integrable.of_bound hJm.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact (hJb x).trans (le_max_left CJ 0))
  have hIn' : Integrable J' (M.P (s, π.1 s)) :=
    Integrable.of_bound hJ'm.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact (hJ'b x).trans (le_max_left CJ' 0))
  have hint := integral_mono hIn hIn' h
  have h2 := mul_le_mul_of_nonneg_left hint M.γ_pos.le
  simp only [bellmanPi]
  linarith

/-- The optimality equation: for an optimal `πstar`, `T J* = J*`. -/
lemma bellmanOpt_costToGo_optimal (M : MDP S A) (πstar : MPolicy S A)
    (hopt : IsOptimal M πstar) (hA2 : Assumption2 M) :
    ∀ s, bellmanOpt M (costToGo M πstar) s = costToGo M πstar s := by
  obtain ⟨C, hC⟩ := M.g_bounded
  have hCh : ∀ p : S × A, |M.g p| ≤ max C 0 := fun p => (hC p).trans (le_max_left _ _)
  set D : ℝ := max C 0 / (1 - M.γ) with hDdef
  have hD0 : 0 ≤ D := by
    rw [hDdef]; exact div_nonneg (le_max_right _ _) (by linarith [M.γ_lt_one])
  have hJsm : Measurable (costToGo M πstar) := measurable_costToGo M πstar
  have hJsb : ∀ s, |costToGo M πstar s| ≤ D := fun s => abs_costToGo_le M πstar hC s
  -- a greedy policy for `J*`
  obtain ⟨πg, hπg, hgeq⟩ := exists_bellmanOpt_eq M hA2 hJsm hCh hJsb
  -- `T J* ≤ J*`
  have hle1 : ∀ s, bellmanPi M πg.1 (costToGo M πstar) s ≤ costToGo M πstar s := by
    intro s
    exact (le_of_eq (hgeq s).symm).trans (bellmanOpt_costToGo_le M πstar hopt.1 hC s)
  -- the geometric bound `max C 0 + γ D = D`
  have hB : max C 0 + M.γ * D ≤ D := by
    have h2 : (1 - M.γ) * D = max C 0 := by
      rw [hDdef, mul_comm, div_mul_cancel₀ _ (by linarith [M.γ_lt_one] : (1:ℝ) - M.γ ≠ 0)]
    have h4 : (1 - M.γ) * D = D - M.γ * D := by ring
    linarith
  -- `T^n J* ≤ J*`
  have hFle : ∀ (n : ℕ) (s : S),
      bellmanIter M πg n (costToGo M πstar) s ≤ costToGo M πstar s := by
    intro n
    induction n with
    | zero => intro s; exact le_rfl
    | succ n ih =>
      intro s
      have hiter : ∀ x, |bellmanIter M πg n (costToGo M πstar) x| ≤ D :=
        abs_bellmanIter_le M πg hJsb hC hD0 hB n
      have hmono := bellmanPi_mono M πg ih hiter hJsb
        (measurable_bellmanIter M πg hJsm n) hJsm s
      exact hmono.trans (hle1 s)
  -- `T^n J_πg = J_πg`
  have hfixg : ∀ n, bellmanIter M πg n (costToGo M πg) = costToGo M πg := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change bellmanPi M πg.1 (bellmanIter M πg n (costToGo M πg)) = costToGo M πg
      rw [ih]
      exact funext fun s => costToGo_bellmanPi M πg hC s
  have hJgm : Measurable (costToGo M πg) := measurable_costToGo M πg
  have hJgb : ∀ s, |costToGo M πg s| ≤ D := fun s => abs_costToGo_le M πg hC s
  have hD2 : ∀ s, |costToGo M πstar s - costToGo M πg s| ≤ D + D := by
    intro s
    have h1 := abs_le.mp (hJsb s)
    have h2 := abs_le.mp (hJgb s)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hcontr := abs_bellmanIter_sub_le M πg (J := costToGo M πstar) (J' := costToGo M πg)
    (D := D + D) hD2 hJsm hJgm hJsb hJgb hC hD0 hB
  -- `J_πg ≤ J*`
  have hJg_le : ∀ s, costToGo M πg s ≤ costToGo M πstar s := by
    intro s
    have hb : ∀ n : ℕ, |bellmanIter M πg n (costToGo M πstar) s - costToGo M πg s| ≤
        M.γ ^ n * max (D + D) 0 := by
      intro n
      have h := hcontr n s
      rwa [hfixg n] at h
    have hlim : Filter.Tendsto (fun n : ℕ => M.γ ^ n * max (D + D) 0)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one M.γ_pos.le M.γ_lt_one).mul_const _
    have habs : Filter.Tendsto
        (fun n : ℕ => |bellmanIter M πg n (costToGo M πstar) s - costToGo M πg s|)
        Filter.atTop (nhds 0) :=
      squeeze_zero (fun n => abs_nonneg _) hb hlim
    have hdiff : Filter.Tendsto
        (fun n : ℕ => bellmanIter M πg n (costToGo M πstar) s - costToGo M πg s)
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [Real.norm_eq_abs] using habs
    have hconv : Filter.Tendsto (fun n : ℕ => bellmanIter M πg n (costToGo M πstar) s)
        Filter.atTop (nhds (costToGo M πg s)) := by
      have h := hdiff.add_const (costToGo M πg s)
      simpa using h
    exact le_of_tendsto hconv (Filter.Eventually.of_forall fun n => hFle n s)
  have hJg_eq : costToGo M πg = costToGo M πstar :=
    funext fun s => le_antisymm (hJg_le s) (hopt.2 πg hπg s)
  intro s
  have h1 : bellmanOpt M (costToGo M πstar) s = bellmanPi M πg.1 (costToGo M πstar) s :=
    hgeq s
  have h2 : bellmanPi M πg.1 (costToGo M πstar) s = costToGo M πstar s := by
    have h := costToGo_bellmanPi M πg hC s
    rwa [hJg_eq] at h
  exact h1.trans h2

/-- App. D.3, proof of Theorem 4(c), first sentence, p. 42. -/
theorem contraction_error_bound (M : MDP S A) (πstar : MPolicy S A)
    (hopt : IsOptimal M πstar) (hA2 : Assumption2 M)
    (N : (S → ℝ) → ℝ)
    (hN_sub : ∀ f g : S → ℝ, (Measurable f ∧ ∃ K : ℝ, ∀ s, |f s| ≤ K) →
      (Measurable g ∧ ∃ K : ℝ, ∀ s, |g s| ≤ K) → N (f + g) ≤ N f + N g)
    (hT : ∀ J J' : S → ℝ, (Measurable J ∧ ∃ K : ℝ, ∀ s, |J s| ≤ K) →
      (Measurable J' ∧ ∃ K : ℝ, ∀ s, |J' s| ≤ K) →
      N (bellmanOpt M J - bellmanOpt M J') ≤ M.γ * N (J - J'))
    (π : MPolicy S A) (hπ : IsFeasible M π) :
    (1 - M.γ) * N (fun s => costToGo M π s - costToGo M πstar s) ≤
      N (fun s => costToGo M π s - bellmanOpt M (costToGo M π) s) := by
  obtain ⟨C, hC⟩ := M.g_bounded
  have hCh : ∀ p : S × A, |M.g p| ≤ max C 0 := fun p => (hC p).trans (le_max_left _ _)
  set D : ℝ := max C 0 / (1 - M.γ) with hDdef
  have hJm : Measurable (costToGo M π) := measurable_costToGo M π
  have hJsm : Measurable (costToGo M πstar) := measurable_costToGo M πstar
  have hJb : ∀ s, |costToGo M π s| ≤ D := fun s => abs_costToGo_le M π hC s
  have hJsb : ∀ s, |costToGo M πstar s| ≤ D := fun s => abs_costToGo_le M πstar hC s
  have hfix := bellmanOpt_costToGo_optimal M πstar hopt hA2
  -- `T J_π` is measurable and bounded
  obtain ⟨πh, -, hheq⟩ := exists_bellmanOpt_eq M hA2 hJm hCh hJb
  have hTm : Measurable fun s => bellmanOpt M (costToGo M π) s := by
    rw [show (fun s => bellmanOpt M (costToGo M π) s)
        = fun s => bellmanPi M πh.1 (costToGo M π) s from funext hheq]
    exact measurable_bellmanPi M πh hJm
  set E : ℝ := max (max C 0) 0 + M.γ * max D 0 with hEdef
  have hTb : ∀ s, |bellmanOpt M (costToGo M π) s| ≤ E := by
    intro s
    rw [hEdef, hheq s]
    exact abs_bellmanPi_le M πh hCh hJb s
  have hTsm : ∀ s, |bellmanOpt M (costToGo M πstar) s| ≤ D := by
    intro s
    rw [hfix s]
    exact hJsb s
  have hTbm : Measurable fun s => bellmanOpt M (costToGo M πstar) s := by
    rw [show (fun s => bellmanOpt M (costToGo M πstar) s) = costToGo M πstar
      from funext hfix]
    exact hJsm
  have hfb : ∀ s, |costToGo M π s - bellmanOpt M (costToGo M π) s| ≤ D + E := by
    intro s
    have h1 := abs_le.mp (hJb s)
    have h2 := abs_le.mp (hTb s)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hgb : ∀ s, |bellmanOpt M (costToGo M π) s - bellmanOpt M (costToGo M πstar) s|
      ≤ E + D := by
    intro s
    have h1 := abs_le.mp (hTb s)
    have h2 := abs_le.mp (hTsm s)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hfm : Measurable fun s => costToGo M π s - bellmanOpt M (costToGo M π) s :=
    hJm.sub hTm
  have hgm : Measurable fun s =>
      bellmanOpt M (costToGo M π) s - bellmanOpt M (costToGo M πstar) s := hTm.sub hTbm
  -- decompose and apply subadditivity/contraction
  have hN1 : N (fun s => costToGo M π s - costToGo M πstar s)
      ≤ N (fun s => costToGo M π s - bellmanOpt M (costToGo M π) s)
        + N (fun s => bellmanOpt M (costToGo M π) s - bellmanOpt M (costToGo M πstar) s) := by
    have hdecomp : (fun s => costToGo M π s - costToGo M πstar s)
        = (fun s => costToGo M π s - bellmanOpt M (costToGo M π) s)
          + (fun s => bellmanOpt M (costToGo M π) s - bellmanOpt M (costToGo M πstar) s) := by
      funext s
      simp only [Pi.add_apply]
      rw [hfix s]
      ring
    rw [hdecomp]
    exact hN_sub _ _ ⟨hfm, ⟨D + E, hfb⟩⟩ ⟨hgm, ⟨E + D, hgb⟩⟩
  have hN2 : N (fun s => bellmanOpt M (costToGo M π) s - bellmanOpt M (costToGo M πstar) s)
      ≤ M.γ * N (fun s => costToGo M π s - costToGo M πstar s) :=
    hT _ _ ⟨hJm, ⟨D, hJb⟩⟩ ⟨hJsm, ⟨D, hJsb⟩⟩
  have hmain : N (fun s => costToGo M π s - costToGo M πstar s)
      ≤ N (fun s => costToGo M π s - bellmanOpt M (costToGo M π) s)
        + M.γ * N (fun s => costToGo M π s - costToGo M πstar s) := by
    linarith
  have hsplit : (1 - M.γ) * N (fun s => costToGo M π s - costToGo M πstar s)
      = N (fun s => costToGo M π s - costToGo M πstar s)
        - M.γ * N (fun s => costToGo M π s - costToGo M πstar s) := by ring
  rw [hsplit]
  linarith

/-- One-sided contraction estimate for `bellmanOpt` in the sup norm. -/
lemma bellmanOpt_sub_le_sup (M : MDP S A) (hA2 : Assumption2 M) {Cg D : ℝ}
    (hCg : ∀ p : S × A, |M.g p| ≤ Cg) {J J' : S → ℝ}
    (hJm : Measurable J) (hJ'm : Measurable J') {KJ KJ' : ℝ}
    (hKJ : ∀ s, |J s| ≤ KJ) (hKJ' : ∀ s, |J' s| ≤ KJ')
    (hD : ∀ s, |J s - J' s| ≤ D) (hD0 : 0 ≤ D) (s : S) :
    bellmanOpt M J s - bellmanOpt M J' s ≤ M.γ * D := by
  obtain ⟨πg', hπg', hgeq'⟩ := exists_bellmanOpt_eq M hA2 hJ'm hCg hKJ'
  haveI hprob : IsProbabilityMeasure (M.P (s, πg'.1 s)) := by
    haveI : IsMarkovKernel M.P := M.P_markov
    infer_instance
  have h1 : bellmanOpt M J s ≤ bellmanPi M πg'.1 J s :=
    bellmanOpt_le_bellmanPi M πg' hπg' J hCg hKJ s
  have hIn : Integrable J (M.P (s, πg'.1 s)) :=
    Integrable.of_bound hJm.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact (hKJ x).trans (le_max_left KJ 0))
  have hIn' : Integrable J' (M.P (s, πg'.1 s)) :=
    Integrable.of_bound hJ'm.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact (hKJ' x).trans (le_max_left KJ' 0))
  have h2 : bellmanPi M πg'.1 J s - bellmanPi M πg'.1 J' s
      = M.γ * ∫ x, (J x - J' x) ∂(M.P (s, πg'.1 s)) := by
    simp only [bellmanPi]
    rw [integral_sub hIn hIn']
    ring
  have h3 : ∫ x, (J x - J' x) ∂(M.P (s, πg'.1 s)) ≤ D := by
    have h := abs_integral_le (μ := M.P (s, πg'.1 s)) (f := fun x => J x - J' x) (D := D) hD
    rw [max_eq_left hD0] at h
    exact (abs_le.mp h).2
  have h4 : M.γ * ∫ x, (J x - J' x) ∂(M.P (s, πg'.1 s)) ≤ M.γ * D :=
    mul_le_mul_of_nonneg_left h3 M.γ_pos.le
  have h5 : bellmanPi M πg'.1 J' s = bellmanOpt M J' s := (hgeq' s).symm
  linarith

/-- (26), App. D.1, p. 37: `‖J_π − J*‖_∞ ≤ (1/(1−γ)) ‖J_π − TJ_π‖_∞`. -/
theorem sup_norm_error_bound (M : MDP S A) (πstar : MPolicy S A)
    (hopt : IsOptimal M πstar) (hA2 : Assumption2 M) (π : MPolicy S A) (hπ : IsFeasible M π) :
    (⨆ s, |costToGo M π s - costToGo M πstar s|) ≤
      1 / (1 - M.γ) * ⨆ s, |costToGo M π s - bellmanOpt M (costToGo M π) s| := by
  obtain ⟨C, hC⟩ := M.g_bounded
  have hCh : ∀ p : S × A, |M.g p| ≤ max C 0 := fun p => (hC p).trans (le_max_left _ _)
  haveI hS : Nonempty S := nonempty_of_isProbabilityMeasure M.ρ
  have hpos : 0 < 1 - M.γ := by linarith [M.γ_lt_one]
  -- subadditivity of the sup norm on bounded measurable functions
  have hN_sub : ∀ f g : S → ℝ, (Measurable f ∧ ∃ K : ℝ, ∀ s, |f s| ≤ K) →
      (Measurable g ∧ ∃ K : ℝ, ∀ s, |g s| ≤ K) →
      (⨆ s, |(f + g) s|) ≤ (⨆ s, |f s|) + (⨆ s, |g s|) := by
    rintro f g ⟨-, Kf, hKf⟩ ⟨-, Kg, hKg⟩
    have hbf : BddAbove (Set.range fun s => |f s|) := by
      refine ⟨Kf, ?_⟩; rintro _ ⟨x, rfl⟩; exact hKf x
    have hbg : BddAbove (Set.range fun s => |g s|) := by
      refine ⟨Kg, ?_⟩; rintro _ ⟨x, rfl⟩; exact hKg x
    refine ciSup_le fun s => ?_
    calc |(f + g) s| = |f s + g s| := rfl
      _ ≤ |f s| + |g s| := abs_add_le _ _
      _ ≤ (⨆ s, |f s|) + (⨆ s, |g s|) := add_le_add (le_ciSup hbf s) (le_ciSup hbg s)
  -- `T` is a γ-contraction for the sup norm
  have hT : ∀ J J' : S → ℝ, (Measurable J ∧ ∃ K : ℝ, ∀ s, |J s| ≤ K) →
      (Measurable J' ∧ ∃ K : ℝ, ∀ s, |J' s| ≤ K) →
      (⨆ s, |bellmanOpt M J s - bellmanOpt M J' s|) ≤ M.γ * (⨆ s, |J s - J' s|) := by
    rintro J J' ⟨hJm, KJ, hKJ⟩ ⟨hJ'm, KJ', hKJ'⟩
    have hbdd : BddAbove (Set.range fun s => |J s - J' s|) := by
      refine ⟨KJ + KJ', ?_⟩
      rintro _ ⟨x, rfl⟩
      rw [abs_le]
      have h1 := abs_le.mp (hKJ x)
      have h2 := abs_le.mp (hKJ' x)
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hbound : ∀ x, |J x - J' x| ≤ (⨆ s, |J s - J' s|) := fun x => le_ciSup hbdd x
    have hN0 : 0 ≤ (⨆ s, |J s - J' s|) :=
      (abs_nonneg _).trans (hbound (Classical.arbitrary S))
    refine ciSup_le fun s => ?_
    have hswap : ∀ x, |J' x - J x| ≤ (⨆ s, |J s - J' s|) := fun x => by
      rw [abs_sub_comm]; exact hbound x
    have hup := bellmanOpt_sub_le_sup M hA2 hCh hJm hJ'm hKJ hKJ' hbound hN0 s
    have hdown := bellmanOpt_sub_le_sup M hA2 hCh (J := J') (J' := J) hJ'm hJm hKJ' hKJ
      hswap hN0 s
    rw [abs_le]
    constructor <;> linarith
  -- apply the contraction bound to `N f = ⨆ s, |f s|`
  have hcontra := contraction_error_bound M πstar hopt hA2
    (fun f : S → ℝ => ⨆ s, |f s|) hN_sub hT π hπ
  have hstep : (⨆ s, |costToGo M π s - costToGo M πstar s|) * (1 - M.γ) ≤
      (⨆ s, |costToGo M π s - bellmanOpt M (costToGo M π) s|) := by
    calc (⨆ s, |costToGo M π s - costToGo M πstar s|) * (1 - M.γ)
        = (1 - M.γ) * (⨆ s, |costToGo M π s - costToGo M πstar s|) := by ring
      _ ≤ (⨆ s, |costToGo M π s - bellmanOpt M (costToGo M π) s|) := hcontra
  calc (⨆ s, |costToGo M π s - costToGo M πstar s|)
      ≤ (⨆ s, |costToGo M π s - bellmanOpt M (costToGo M π) s|) / (1 - M.γ) :=
        (le_div_iff₀ hpos).mpr hstep
    _ = 1 / (1 - M.γ) * (⨆ s, |costToGo M π s - bellmanOpt M (costToGo M π) s|) := by
        ring

end PGLandscape.Concentrability

open MeasureTheory ProbabilityTheory

/-- (26), App. D.1, p. 37: for every `π ∈ Π`, `‖J_π − J*‖_∞ ≤ (1/(1−γ)) ‖J_π − TJ_π‖_∞`, with
`J* = J_{π*}`. Both families are bounded, so the real suprema are the sup norms. -/
theorem solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : PGLandscape.Closure.MDP S A) (πstar : PGLandscape.Closure.MPolicy S A)
    (hopt : PGLandscape.Closure.IsOptimal M πstar) (hA2 : PGLandscape.Closure.Assumption2 M)
    (π : PGLandscape.Closure.MPolicy S A) (hπ : PGLandscape.Closure.IsFeasible M π) :
    (⨆ s, |PGLandscape.Closure.costToGo M π s - PGLandscape.Closure.costToGo M πstar s|) ≤
      1 / (1 - M.γ) * ⨆ s, |PGLandscape.Closure.costToGo M π s - PGLandscape.Closure.bellmanOpt M (PGLandscape.Closure.costToGo M π) s| :=
  PGLandscape.Concentrability.sup_norm_error_bound M πstar hopt hA2 π hπ