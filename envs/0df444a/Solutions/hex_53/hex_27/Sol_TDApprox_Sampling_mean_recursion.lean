-- Prove2me | solution 1 for TDApprox.Sampling.mean_recursion
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:41:38.482392+00:00
-- url     : https://prove2.me/submissions/033cda8d-56fe-4f52-b944-c1f6e87cf1fc

import Mathlib
import Definitions.hex_b0.hex_07.Def_TDApprox_Sampling_Model

open MeasureTheory ProbabilityTheory TDApprox.Sampling

theorem solution
    {S Ω : Type*} [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q : S → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq : HasSum q 1)
    (P : Kernel S S) [IsMarkovKernel P] (I J : ℕ → Ω → S)
    (hsample : IsQSample μ q P I J)
    (K : ℕ)
    (g : S → S → ℝ) (φ : S → Fin K → ℝ)
    (hg : ∃ Bg : ℝ, ∀ i j, |g i j| ≤ Bg)
    (hφ : ∃ Bφ : ℝ, ∀ i k, |φ i k| ≤ Bφ)
    (α : ℝ) (γ : ℕ → ℝ) (r₀ : Fin K → ℝ) :
    ∀ t,
      Integrable (fun ω => qIter α γ g φ r₀ I J t ω) μ ∧
      ∫ ω, qIter α γ g φ r₀ I J (t + 1) ω ∂μ =
        (∫ ω, qIter α γ g φ r₀ I J t ω ∂μ) +
          (γ t) • (qBias q P g φ +
            Matrix.mulVec (qDrift q P α φ)
              (∫ ω, qIter α γ g φ r₀ I J t ω ∂μ)) := by
  classical
  obtain ⟨hmeas, hind, hlaw⟩ := hsample
  obtain ⟨Bg, hBg⟩ := hg
  obtain ⟨Bφ, hBφ⟩ := hφ
  set r := qIter α γ g φ r₀ I J with hr
  let X : ℕ → Ω → S × S := fun t ω => (I t ω, J t ω)
  have hXm : ∀ t, Measurable (X t) := fun t => (hmeas t).1.prodMk (hmeas t).2
  -- the law of `X t` is `q ⊗ P`
  let ν0 : Measure S := Measure.sum (fun i => ENNReal.ofReal (q i) • Measure.dirac i)
  have hν0 : ∀ i, ν0 {i} = ENNReal.ofReal (q i) := by
    intro i
    simp only [ν0, Measure.sum_apply _ (measurableSet_singleton i), Measure.smul_apply,
      smul_eq_mul]
    rw [tsum_eq_single i]
    · simp
    · intro k hk
      simp [Measure.dirac_apply', Ne.symm hk]
  have : IsProbabilityMeasure ν0 := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hq0 hq.summable, hq.tsum_eq, ENNReal.ofReal_one]
  have hmap : ∀ t, μ.map (X t) = ν0 ⊗ₘ P := by
    intro t
    rw [Measure.ext_iff_singleton]
    rintro ⟨i, j⟩
    rw [Measure.map_apply (hXm t) (measurableSet_singleton _), ← Set.singleton_prod_singleton,
      Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
      lintegral_singleton, hν0, mul_comm, ← hlaw t i j]
    congr 1
  have hlawint : ∀ t (h : S × S → ℝ) (C : ℝ), (∀ x, |h x| ≤ C) →
      ∫ ω, h (X t ω) ∂μ = ∑' i, q i * ∫ j, h (i, j) ∂(P i) := by
    intro t h C hC
    have hhm : StronglyMeasurable h := (measurable_of_countable h).stronglyMeasurable
    rw [← integral_map (hXm t).aemeasurable hhm.aestronglyMeasurable, hmap t,
      Measure.integral_compProd (Integrable.of_bound hhm.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x))]
    have hint2 : Integrable (fun a => ∫ b, h (a, b) ∂(P a)) ν0 := by
      refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun a => ?_)
      have := norm_integral_le_of_norm_le_const (μ := P a) (f := fun b => h (a, b)) (C := C)
        (Filter.Eventually.of_forall fun b => by simpa [Real.norm_eq_abs] using hC (a, b))
      simpa using this
    rw [integral_sum_measure hint2]
    congr 1
    ext i
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hq0 i), smul_eq_mul]
  -- independence of `X t` from the past
  let m : ℕ → MeasurableSpace Ω := fun t => MeasurableSpace.comap (X t) inferInstance
  have hm_le : ∀ t, m t ≤ ‹MeasurableSpace Ω› := fun t => (hXm t).comap_le
  have hiind : iIndep m μ := (iIndepFun_iff_iIndep _ _ _).1 hind
  let F : ℕ → MeasurableSpace Ω := fun t => ⨆ s ∈ Set.Iio t, m s
  have hindep : ∀ t, Indep (F t) (m t) μ := by
    intro t
    have := indep_iSup_of_disjoint hm_le hiind (S := Set.Iio t) (T := {t}) (by simp)
    simp only [Set.mem_singleton_iff, iSup_iSup_eq_left] at this
    exact this
  have hXF : ∀ t, Measurable[m t] (X t) := fun t => Measurable.of_comap_le le_rfl
  have hFmono : ∀ t, F t ≤ F (t + 1) := fun t =>
    biSup_mono (fun s hs => by simp only [Set.mem_Iio] at hs ⊢; omega)
  have hmF : ∀ t, m t ≤ F (t + 1) := fun t =>
    le_biSup (fun s => m s) (by simp : t ∈ Set.Iio (t + 1))
  let G : ℕ → (Fin K → ℝ) × (S × S) → (Fin K → ℝ) := fun t p =>
    p.1 + (γ t * (g p.2.1 p.2.2 + α * (φ p.2.2 ⬝ᵥ p.1) - (φ p.2.1 ⬝ᵥ p.1))) • φ p.2.1
  have hG : ∀ t, Measurable (G t) := by
    intro t
    apply measurable_from_prod_countable_left
    intro y
    apply Continuous.measurable
    simp only [G]
    fun_prop
  have hrstep : ∀ t ω, r (t + 1) ω = G t (r t ω, X t ω) := fun t ω => rfl
  have hrF : ∀ t, Measurable[F t] (r t) := by
    intro t
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      have : Measurable[F (t + 1)] (fun ω => (r t ω, X t ω)) :=
        (ih.mono (hFmono t) le_rfl).prodMk ((hXF t).mono (hmF t) le_rfl)
      exact (hG t).comp this
  have hrm : ∀ t l, Measurable (fun ω => r t ω l) := fun t l =>
    (measurable_pi_apply l).comp ((hrF t).mono (iSup₂_le fun s _ => hm_le s) le_rfl)
  have hind2 : ∀ t (c : S × S → ℝ) l,
      ∫ ω, c (X t ω) * r t ω l ∂μ = (∫ ω, c (X t ω) ∂μ) * ∫ ω, r t ω l ∂μ := by
    intro t c l
    have hI : IndepFun (fun ω => c (X t ω)) (fun ω => r t ω l) μ := by
      rw [IndepFun_iff_Indep]
      refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (hindep t).symm ?_) ?_
      · exact ((measurable_pi_apply l).comp (hrF t)).comap_le
      · exact ((measurable_of_countable c).comp (hXF t)).comap_le
    exact hI.integral_mul_eq_mul_integral
      ((measurable_of_countable c).comp (hXm t)).aestronglyMeasurable
      (hrm t l).aestronglyMeasurable
  have hcomp : ∀ t ω k, r (t + 1) ω k = r t ω k + γ t * (g (X t ω).1 (X t ω).2 * φ (X t ω).1 k) +
      ∑ l, γ t * ((φ (X t ω).1 k * (α * φ (X t ω).2 l - φ (X t ω).1 l)) * r t ω l) := by
    intro t ω k
    rw [hrstep, ← Finset.mul_sum]
    simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
    rw [show ∑ l, φ (X t ω).1 k * (α * φ (X t ω).2 l - φ (X t ω).1 l) * r t ω l =
        φ (X t ω).1 k * (∑ l, α * (φ (X t ω).2 l * r t ω l) - ∑ l, φ (X t ω).1 l * r t ω l) by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring]
    simp only [← Finset.mul_sum]
    ring
  have hbdd : ∀ t (c : S × S → ℝ) (C : ℝ), (∀ x, |c x| ≤ C) →
      Integrable (fun ω => c (X t ω)) μ := fun t c C hC =>
    Integrable.of_bound ((measurable_of_countable c).comp (hXm t)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC (X t ω))
  have hBc : ∀ k l (x : S × S), |φ x.1 k * (α * φ x.2 l - φ x.1 l)| ≤ Bφ * (|α| * Bφ + Bφ) := by
    intro k l x
    have h0 : 0 ≤ Bφ := (abs_nonneg _).trans (hBφ x.1 k)
    rw [abs_mul]
    refine mul_le_mul (hBφ _ _) ((abs_sub _ _).trans (add_le_add ?_ (hBφ _ _))) (abs_nonneg _) h0
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hBφ _ _) (abs_nonneg _)
  have hBb : ∀ k (x : S × S), |g x.1 x.2 * φ x.1 k| ≤ Bg * Bφ := by
    intro k x
    rw [abs_mul]
    exact mul_le_mul (hBg _ _) (hBφ _ _) (abs_nonneg _) ((abs_nonneg _).trans (hBg x.1 x.2))
  have hint : ∀ t l, Integrable (fun ω => r t ω l) μ := by
    intro t
    induction t with
    | zero => intro l; exact integrable_const _
    | succ t ih =>
      intro k
      simp_rw [hcomp]
      refine ((ih k).add ((hbdd t (fun x : S × S => g x.1 x.2 * φ x.1 k) _ (hBb k)).const_mul _)).add
        (integrable_finsetSum _ fun l _ => ?_)
      exact (((ih l).bdd_mul ((measurable_of_countable
        (fun x : S × S => φ x.1 k * (α * φ x.2 l - φ x.1 l))).comp (hXm t)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact hBc k l (X t ω))).const_mul _)
  have hintv : ∀ t, Integrable (r t) μ := fun t => integrable_pi_iff.2 (hint t)
  intro t
  refine ⟨hintv t, ?_⟩
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    eval_integral (hint t), eval_integral (hint (t + 1))]
  simp_rw [hcomp]
  have hb : Integrable (fun ω => g (X t ω).1 (X t ω).2 * φ (X t ω).1 k) μ :=
    hbdd t (fun x : S × S => g x.1 x.2 * φ x.1 k) _ (hBb k)
  have hc : ∀ l, Integrable
      (fun ω => φ (X t ω).1 k * (α * φ (X t ω).2 l - φ (X t ω).1 l) * r t ω l) μ := fun l =>
    (hint t l).bdd_mul ((measurable_of_countable
      (fun x : S × S => φ x.1 k * (α * φ x.2 l - φ x.1 l))).comp (hXm t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hBc k l (X t ω))
  have h1 : Integrable (fun ω => r t ω k + γ t * (g (X t ω).1 (X t ω).2 * φ (X t ω).1 k)) μ :=
    (hint t k).add (hb.const_mul _)
  have h2 : Integrable (fun ω => ∑ l, γ t *
      (φ (X t ω).1 k * (α * φ (X t ω).2 l - φ (X t ω).1 l) * r t ω l)) μ :=
    integrable_finsetSum _ fun l _ => (hc l).const_mul _
  rw [integral_add h1 h2,
    integral_add (hint t k) (hb.const_mul _), integral_const_mul,
    integral_finsetSum _ fun l _ => (hc l).const_mul _]
  simp only [integral_const_mul]
  rw [add_assoc, mul_add, Finset.mul_sum]
  congr 2
  · congr 1
    refine (hlawint t (fun x : S × S => g x.1 x.2 * φ x.1 k) _ (hBb k)).trans ?_
    unfold qBias TDApprox.Conv.gbar
    refine tsum_congr fun i => ?_
    simp only
    rw [integral_mul_const]
    ring
  · refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    refine (hind2 t (fun x : S × S => φ x.1 k * (α * φ x.2 l - φ x.1 l)) l).trans ?_
    congr 1
    refine (hlawint t _ _ (hBc k l)).trans ?_
    unfold qDrift
    refine tsum_congr fun i => ?_
    simp only
    have hφi : Integrable (fun j => φ j l) (P i) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable Bφ
        (Filter.Eventually.of_forall fun j => by rw [Real.norm_eq_abs]; exact hBφ j l)
    rw [integral_const_mul, integral_sub (hφi.const_mul _) (integrable_const _),
      integral_const_mul]
    simp
    ring
