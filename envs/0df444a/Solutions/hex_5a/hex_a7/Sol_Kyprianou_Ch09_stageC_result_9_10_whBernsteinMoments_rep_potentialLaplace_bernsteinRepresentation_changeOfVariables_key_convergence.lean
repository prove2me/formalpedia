-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T07:40:25.455182+00:00
-- url     : https://prove2.me/submissions/c5c5175b-6758-4103-a2d3-fe72cd409883

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
import Theorems.hex_45.hex_d6.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem
import Theorems.hex_7c.hex_5f.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentTendsto
import Theorems.hex_8b.hex_b5.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_laplace_lim
import Theorems.hex_d2.hex_76.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_gamma_zero
import Theorems.hex_4c.hex_0f.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_weak
import Theorems.hex_cc.hex_79.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_integrable_ge_one
import Theorems.hex_ee.hex_9b.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_smallx
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology Polynomial

namespace Kyprianou.Ch09


/-- The step-`h` Hausdorff difference sum `∑ i, (-1)^i C(j,i) g (x + i * h)`. -/
noncomputable def hsumh (j : ℕ) (g : ℝ → ℝ) (x : ℝ) (h : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * g (x + i * h)

theorem hsumh_zero (g : ℝ → ℝ) (x : ℝ) (h : ℝ) : hsumh 0 g x h = g x := by
  simp [hsumh]

theorem hsumh_neg (j : ℕ) (g : ℝ → ℝ) (x : ℝ) (h : ℝ) :
    hsumh j (-g) x h = - hsumh j g x h := by
  simp only [hsumh, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem hsumh_succ_sub (j : ℕ) (g : ℝ → ℝ) (x : ℝ) (h : ℝ) :
    hsumh (j + 1) g x h = hsumh j g x h - hsumh j g (x + h) h := by
  have step1 : ∀ i : ℕ, (-1 : ℝ) ^ (i + 1) * ((j + 1).choose (i + 1) : ℝ) * g (x + ((i : ℝ) + 1) * h)
      = (-1) * ((-1 : ℝ) ^ i * (j.choose i : ℝ) * g ((x + h) + (i : ℝ) * h))
        + (-1) * ((-1 : ℝ) ^ i * (j.choose (i + 1) : ℝ) * g (x + ((i : ℝ) + 1) * h)) := by
    intro i
    rw [Nat.choose_succ_succ]
    push_cast
    have hx : x + ((i : ℝ) + 1) * h = (x + h) + (i : ℝ) * h := by ring
    rw [hx]
    ring
  have step2 : ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (i + 1) * ((j + 1).choose (i + 1) : ℝ) * g (x + ((i : ℝ) + 1) * h)
      = - hsumh j g (x + h) h + (hsumh j g x h - g x) := by
    rw [Finset.sum_congr rfl (fun i _ => step1 i), Finset.sum_add_distrib]
    have hA : ∑ i ∈ Finset.range (j + 1), (-1) * ((-1 : ℝ) ^ i * (j.choose i : ℝ) * g ((x + h) + (i : ℝ) * h))
        = - hsumh j g (x + h) h := by
      rw [← Finset.mul_sum]
      simp [hsumh]
    have hB : ∑ i ∈ Finset.range (j + 1), (-1) * ((-1 : ℝ) ^ i * (j.choose (i + 1) : ℝ) * g (x + ((i : ℝ) + 1) * h))
        = hsumh j g x h - g x := by
      have hB1 : ∀ i : ℕ, (-1) * ((-1 : ℝ) ^ i * (j.choose (i + 1) : ℝ) * g (x + ((i : ℝ) + 1) * h))
          = (-1 : ℝ) ^ (i + 1) * (j.choose (i + 1) : ℝ) * g (x + ((i : ℝ) + 1) * h) := by
        intro i; ring
      rw [Finset.sum_congr rfl (fun i _ => hB1 i)]
      have hB2 : ∑ i ∈ Finset.range (j + 2), (-1 : ℝ) ^ i * (j.choose i : ℝ) * g (x + (i : ℝ) * h)
          = hsumh j g x h := by
        rw [Finset.sum_range_succ]
        have hz : (j.choose (j + 1) : ℝ) = 0 := by
          rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]; simp
        rw [hz]; simp [hsumh]
      rw [Finset.sum_range_succ'] at hB2
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.cast_zero,
        zero_mul, add_zero] at hB2
      have hB3 : (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (i + 1) * (j.choose (i + 1) : ℝ)
            * g (x + ((i : ℝ) + 1) * h))
          = ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (i + 1) * (j.choose (i + 1) : ℝ)
            * g (x + ((i + 1 : ℕ) : ℝ) * h) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        push_cast
        ring_nf
      rw [hB3]
      linarith [hB2]
    rw [hA, hB]
  have step3 : hsumh (j + 1) g x h
      = g x + ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (i + 1) * ((j + 1).choose (i + 1) : ℝ) * g (x + ((i : ℝ) + 1) * h) := by
    have e0 : hsumh (j + 1) g x h
        = g x + ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (i + 1) * ((j + 1).choose (i + 1) : ℝ)
            * g (x + ((i + 1 : ℕ) : ℝ) * h) := by
      rw [hsumh, Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero,
        zero_mul, add_zero]
      exact add_comm _ _
    rw [e0]
    refine congrArg _ (Finset.sum_congr rfl (fun i _ => ?_))
    push_cast
    ring_nf
  rw [step3, step2]
  ring

theorem iteratedDeriv_neg (n : ℕ) (g : ℝ → ℝ) :
    iteratedDeriv n (-g) = - iteratedDeriv n g := by
  induction n with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    funext x
    have e1 : iteratedDeriv (n + 1) (-g) x = deriv (iteratedDeriv n (-g)) x := by
      rw [iteratedDeriv_succ]
    have e2 : iteratedDeriv (n + 1) g x = deriv (iteratedDeriv n g) x := by
      rw [iteratedDeriv_succ]
    rw [e1, Pi.neg_apply, e2, ih, deriv.neg]

/-- Smoothness of the derivative on the open half-line: if `f` is `C^∞` on
`Ioi 0` (in the `ContDiffOn` sense), so is `deriv f`. Proved through
`fderivWithin` on the open set, where `deriv` agrees with `derivWithin`. -/
theorem contDiffOn_deriv_Ioi {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioi 0)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (deriv f) (Set.Ioi 0) := by
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ f (Set.Ioi 0)) (Set.Ioi 0) :=
    hf.fderivWithin (uniqueDiffOn_Ioi 0) (by simp)
  have happ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fderivWithin ℝ f (Set.Ioi 0) x 1) (Set.Ioi 0) :=
    hfd.clm_apply contDiffOn_const
  refine happ.congr (fun x hx => ?_)
  rw [← derivWithin_of_isOpen isOpen_Ioi hx]
  rfl

/-- The v2 completely monotone predicate is preserved by `f ↦ -deriv f`. -/
theorem cm_neg_deriv {f : ℝ → ℝ}
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) :
    StochasticOrders.LaplaceTransform.CompletelyMonotone (- deriv f) := by
  obtain ⟨hcd, hsign⟩ := hf
  constructor
  · exact (contDiffOn_deriv_Ioi hcd).neg
  · intro n x hx
    have h1 : iteratedDeriv n (- deriv f) x = - iteratedDeriv (n + 1) f x := by
      rw [iteratedDeriv_neg, iteratedDeriv_succ', Pi.neg_apply]
    rw [h1]
    have h2 := hsign (n + 1) x hx
    have h3 : (-1 : ℝ) ^ n * (- iteratedDeriv (n + 1) f x) = (-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) f x := by
      rw [pow_succ]; ring
    rw [h3]; exact h2

theorem cm_differentiableAt {g : ℝ → ℝ}
    (hg : StochasticOrders.LaplaceTransform.CompletelyMonotone g) {y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ g y :=
  (hg.1.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hy)

theorem deriv_hsumh_at {j : ℕ} {g : ℝ → ℝ}
    (hg : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ g y) {x : ℝ} (hx : 0 < x) {h : ℝ} (hh : 0 ≤ h) :
    deriv (fun y => hsumh j g y h) x = hsumh j (deriv g) x h := by
  have hterm : ∀ i : ℕ, deriv (fun y : ℝ => g (y + (i : ℝ) * h)) x
      = deriv g (x + (i : ℝ) * h) := by
    intro i
    have h1 : HasDerivAt (fun y : ℝ => y + (i : ℝ) * h) 1 x := by
      simpa using (hasDerivAt_id x).add_const ((i : ℝ) * h)
    have hpos : 0 < x + (i : ℝ) * h := by
      have hnn : (0 : ℝ) ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) hh
      linarith
    have h2 : HasDerivAt (fun y : ℝ => g (y + (i : ℝ) * h)) (deriv g (x + (i : ℝ) * h) * 1) x :=
      ((hg (x + (i : ℝ) * h) hpos).hasDerivAt).comp x h1
    rw [mul_one] at h2
    exact h2.deriv
  have hda : ∀ i : ℕ, DifferentiableAt ℝ (fun y : ℝ => g (y + (i : ℝ) * h)) x := by
    intro i
    have h1 : HasDerivAt (fun y : ℝ => y + (i : ℝ) * h) 1 x := by
      simpa using (hasDerivAt_id x).add_const ((i : ℝ) * h)
    have hpos : 0 < x + (i : ℝ) * h := by
      have hnn : (0 : ℝ) ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) hh
      linarith
    have h2 : HasDerivAt (fun y : ℝ => g (y + (i : ℝ) * h)) (deriv g (x + (i : ℝ) * h) * 1) x :=
      ((hg (x + (i : ℝ) * h) hpos).hasDerivAt).comp x h1
    exact h2.differentiableAt
  have hd : ∀ i ∈ Finset.range (j + 1), DifferentiableAt ℝ
      (fun y : ℝ => (-1 : ℝ) ^ i * (j.choose i : ℝ) * g (y + (i : ℝ) * h)) x := by
    intro i _
    apply DifferentiableAt.const_mul
    exact hda i
  show deriv (fun y => ∑ i ∈ Finset.range (j + 1),
      (-1 : ℝ) ^ i * (j.choose i : ℝ) * g (y + (i : ℝ) * h)) x =
    ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * deriv g (x + (i : ℝ) * h)
  rw [deriv_fun_sum hd]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [deriv_const_mul _ (hda i), hterm i]

theorem diffAt_sum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (differentiableAt_const (0 : ℝ))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem contOn_sum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun y => ∑ i ∈ s, f i y) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (continuousOn_const (c := (0 : ℝ)) (s := t))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem hsumh_differentiableAt {j : ℕ} {g : ℝ → ℝ}
    (hg : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ g y) {x : ℝ} (hx : 0 < x) {h : ℝ} (hh : 0 ≤ h) :
    DifferentiableAt ℝ (fun y => hsumh j g y h) x := by
  show DifferentiableAt ℝ (fun y => ∑ i ∈ Finset.range (j + 1),
    (-1 : ℝ) ^ i * (j.choose i : ℝ) * g (y + (i : ℝ) * h)) x
  apply diffAt_sum
  intro i _
  apply DifferentiableAt.const_mul
  have hpos : 0 < x + (i : ℝ) * h := by
    have hnn : (0 : ℝ) ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) hh
    linarith
  have h1 : HasDerivAt (fun y : ℝ => y + (i : ℝ) * h) 1 x := by
    simpa using (hasDerivAt_id x).add_const ((i : ℝ) * h)
  have h2 : HasDerivAt (fun y : ℝ => g (y + (i : ℝ) * h)) (deriv g (x + (i : ℝ) * h) * 1) x :=
    ((hg (x + (i : ℝ) * h) hpos).hasDerivAt).comp x h1
  exact h2.differentiableAt

theorem hsumh_nonneg : ∀ (j : ℕ) (g : ℝ → ℝ),
    StochasticOrders.LaplaceTransform.CompletelyMonotone g →
    ∀ (x : ℝ), 0 < x → ∀ (h : ℝ), 0 < h → 0 ≤ hsumh j g x h := by
  intro j
  induction j with
  | zero =>
    intro g hg x hx h _
    rw [hsumh_zero]
    have h0 := hg.2 0 x hx
    simpa [iteratedDeriv_zero] using h0
  | succ j ih =>
    intro g hg x hx h hh
    have hdiff : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ g y :=
      fun y hy => cm_differentiableAt hg hy
    have hftc : hsumh j g (x + h) h - hsumh j g x h
        = ∫ t in (0 : ℝ)..h, hsumh j (deriv g) (x + t) h := by
      have e1 : ∫ t in (0 : ℝ)..h, hsumh j (deriv g) (x + t) h
          = ∫ t in x..(x + h), hsumh j (deriv g) t h := by
        simpa using (intervalIntegral.integral_comp_add_left
          (f := fun t => hsumh j (deriv g) t h) (a := 0) (b := h) x)
      have e2 : ∫ t in x..(x + h), hsumh j (deriv g) t h
          = ∫ t in x..(x + h), deriv (fun y => hsumh j g y h) t := by
        apply intervalIntegral.integral_congr
        intro t ht
        have htpos : 0 < t := by
          have hmem : t ∈ Set.uIcc x (x + h) := ht
          rw [Set.uIcc_of_le (by linarith : x ≤ x + h)] at hmem
          linarith [hmem.1]
        rw [deriv_hsumh_at hdiff htpos hh.le]
      have e3 : ∫ t in x..(x + h), deriv (fun y => hsumh j g y h) t
          = hsumh j g (x + h) h - hsumh j g x h := by
        apply intervalIntegral.integral_deriv_eq_sub
        · intro y hy
          have hypos : 0 < y := by
            rw [Set.uIcc_of_le (by linarith : x ≤ x + h)] at hy
            linarith [hy.1]
          exact hsumh_differentiableAt hdiff hypos hh.le
        · have hcont : ContinuousOn (deriv (fun y => hsumh j g y h)) (Set.uIcc x (x + h)) := by
            rw [Set.uIcc_of_le (by linarith : x ≤ x + h)]
            refine ContinuousOn.congr ?_ (fun y hy => deriv_hsumh_at hdiff (lt_of_lt_of_le hx hy.1) hh.le)
            apply contOn_sum
            intro i _
            apply ContinuousOn.mul continuousOn_const
            apply ContinuousOn.comp (g := deriv g) (f := fun y : ℝ => y + (i : ℝ) * h)
            · exact (contDiffOn_deriv_Ioi hg.1).continuousOn
            · exact continuousOn_id.add continuousOn_const
            · intro y hy
              have hi : (0 : ℝ) ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) hh.le
              show (0 : ℝ) < y + (i : ℝ) * h
              simp only [Set.mem_Icc] at hy
              linarith [hy.1]
          exact hcont.intervalIntegrable
      rw [e1, e2, e3]
    have hnn : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) h → 0 ≤ hsumh j (- deriv g) (x + t) h := by
      intro t ht
      exact ih (- deriv g) (cm_neg_deriv hg) (x + t) (by linarith [ht.1]) h hh
    have hInt : 0 ≤ ∫ t in (0 : ℝ)..h, hsumh j (- deriv g) (x + t) h :=
      intervalIntegral.integral_nonneg hh.le hnn
    have heq : ∫ t in (0 : ℝ)..h, hsumh j (- deriv g) (x + t) h
        = - ∫ t in (0 : ℝ)..h, hsumh j (deriv g) (x + t) h := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _
      show hsumh j (- deriv g) (x + t) h = - hsumh j (deriv g) (x + t) h
      exact hsumh_neg j (deriv g) (x + t) h
    rw [hsumh_succ_sub]
    linarith [hftc, hInt, heq]

/-- Integrability on `Icc 0 1` of a continuous, pointwise-bounded function
against a finite measure (the CONV-INT1 `Integrable.mono'` pattern). -/
theorem intOn_of_continuous_bounded {ν : Measure ℝ} [IsFiniteMeasure ν]
    {h : ℝ → ℝ} (hcont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖h u‖ ≤ C) :
    IntegrableOn h (Set.Icc 0 1) ν := by
  haveI : IsFiniteMeasure (ν.restrict (Set.Icc 0 1)) :=
    isFiniteMeasure_of_le ν Measure.restrict_le_self
  apply MeasureTheory.Integrable.mono' (integrable_const C)
  · exact hcont.aestronglyMeasurable measurableSet_Icc
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
    exact hC u hu

/-- The integral of a polynomial against any finite measure is the
coefficient-weighted sum of the moment integrals. -/
theorem poly_integral (p : ℝ[X]) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ν
      = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j *
        ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂ν := by
  have hexp : (fun u : ℝ => p.eval u)
      = (fun u : ℝ => ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * u ^ j) :=
    funext fun u => Polynomial.eval_eq_sum_range u
  rw [hexp, integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
  · intro j _
    apply intOn_of_continuous_bounded
      (ν := ν) (C := |p.coeff j|)
    · exact (continuous_const.mul (continuous_pow j)).continuousOn
    · exact abs_nonneg _
    · intro u hu
      obtain ⟨hu0, hu1⟩ := Set.mem_Icc.1 hu
      have h1 : ‖p.coeff j * u ^ j‖ = |p.coeff j| * u ^ j := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg hu0 j)]
      rw [h1]
      calc |p.coeff j| * u ^ j ≤ |p.coeff j| * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hu0 hu1) (abs_nonneg _)
        _ = |p.coeff j| := mul_one _

/-- The Hausdorff difference condition at a general base point `x > 0` and
step `s > 0`, for the sequence `k ↦ f (x + k * s)`: this is `hsumh_nonneg`
read at the shifted base point `x + k * s`. -/
theorem hausdorff_hyp_gen (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f)
    (x s : ℝ) (hx : 0 < x) (hs : 0 < s) (j k : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) *
      f (x + ((k + i : ℕ) : ℝ) * s) := by
  have hks : (0 : ℝ) ≤ (k : ℝ) * s := mul_nonneg (Nat.cast_nonneg k) hs.le
  have h := hsumh_nonneg j f hf (x + (k : ℝ) * s) (by linarith) s hs
  rw [hsumh] at h
  have heq : (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) *
        f (x + ((k + i : ℕ) : ℝ) * s))
      = ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) *
        f ((x + (k : ℝ) * s) + (i : ℝ) * s) := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    congr 1
    push_cast
    ring
  rw [heq]
  exact h

/-- The base-point-`x` Post–Widder approximant measures, in the exact
finite-sum form printed in the CONV-LAPCONV statement. -/
noncomputable def pwMuX (f : ℝ → ℝ) (x : ℝ) (m : ℕ) : Measure ℝ :=
  ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
    (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
      f (x + (k : ℝ) + (i : ℝ)))).toNNReal • Measure.dirac ((k : ℝ) / m)

/-- Transport to the B2-W2 form (the sequence `a k = f (x + k)` evaluated
at `k + i`). -/
theorem pwMuX_eq (f : ℝ → ℝ) (x : ℝ) (m : ℕ) :
    pwMuX f x m = ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
      (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
        f (x + ((k + i : ℕ) : ℝ)))).toNNReal • Measure.dirac ((k : ℝ) / m) := by
  unfold pwMuX
  apply Finset.sum_congr rfl
  intro k _
  have hw : (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
        f (x + (k : ℝ) + (i : ℝ)))
      = ∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
        f (x + ((k + i : ℕ) : ℝ)) := by
    apply Finset.sum_congr rfl
    intro i _
    have harg : x + (k : ℝ) + (i : ℝ) = x + ((k + i : ℕ) : ℝ) := by push_cast; ring
    rw [harg]
  rw [hw]

/-- Restricting the finite Dirac sum to `Icc 0 1` replaces each Dirac mass
by `0` at nodes outside the interval (the CONV-NODESUM restriction
calculus, with `Icc 0 1` in place of `Ioi 0`). -/
theorem gamma_restrict_Icc (m : ℕ) (w : ℕ → ℝ) :
    (∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m)).restrict
        (Set.Icc 0 1)
      = ∑ k ∈ Finset.range (m + 1), (w k).toNNReal •
          (if ((k : ℝ) / m) ∈ Set.Icc (0 : ℝ) 1 then Measure.dirac ((k : ℝ) / m) else 0) := by
  classical
  ext s hs
  rw [MeasureTheory.Measure.restrict_apply hs, MeasureTheory.Measure.finsetSum_apply,
    MeasureTheory.Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hak : ((k : ℝ) / m) ∈ Set.Icc (0 : ℝ) 1
  · rw [if_pos hak, MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.dirac_apply, MeasureTheory.Measure.dirac_apply]
    by_cases has : ((k : ℝ) / m) ∈ s
    · rw [Set.indicator_of_mem (Set.mem_inter has hak), Set.indicator_of_mem has]
    · rw [Set.indicator_of_notMem (fun h => has h.1), Set.indicator_of_notMem has]
  · rw [if_neg hak, MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.dirac_apply, Set.indicator_of_notMem (fun h => hak h.2)]
    simp

/-- Every node `k / m` with `k ≤ m` lies in `Icc 0 1`. -/
theorem node_mem_Icc (m k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
    ((k : ℝ) / m) ∈ Set.Icc (0 : ℝ) 1 := by
  have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · rcases eq_or_ne m 0 with rfl | hm0
    · have hk0 : k = 0 := by omega
      rw [hk0]; simp
    · have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
      rw [div_le_iff₀ hmpos, one_mul]
      exact Nat.cast_le.2 hkm

/-- `u ↦ u ^ s` is continuous on `Icc 0 1` for `s > 0` (at `u = 0` via the
`0 ≤ s` branch of `Real.continuousAt_rpow_const`). -/
theorem rpow_continuousOn {s : ℝ} (hs : 0 < s) :
    ContinuousOn (fun u : ℝ => u ^ s) (Set.Icc (0 : ℝ) 1) :=
  fun u _ => (Real.continuousAt_rpow_const u s (Or.inr hs.le)).continuousWithinAt

/-- The node-sum evaluation: for nonnegative weights `w`, the `u^θ`
integral against the finite Dirac sum is the explicit node sum
(the CONV-NODESUM lintegral route, with the `Icc 0 1` set integral). -/
theorem eval_rpow_aux (m : ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (θ : ℝ) (hθ : 0 < θ) :
    ∫ u in Set.Icc (0 : ℝ) 1, u ^ θ
        ∂(∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m))
      = ∑ k ∈ Finset.range (m + 1), w k * ((k : ℝ) / m) ^ θ := by
  classical
  have hrestr : (∑ k ∈ Finset.range (m + 1), (w k).toNNReal •
        Measure.dirac ((k : ℝ) / m)).restrict (Set.Icc (0 : ℝ) 1)
      = ∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m) := by
    rw [gamma_restrict_Icc]
    apply Finset.sum_congr rfl
    intro k hk
    rw [if_pos (node_mem_Icc m k hk)]
  calc ∫ u in Set.Icc (0 : ℝ) 1, u ^ θ
          ∂(∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m))
      = (∫⁻ u, ENNReal.ofReal (u ^ θ)
          ∂((∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m)).restrict
            (Set.Icc (0 : ℝ) 1))).toReal := by
        apply MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
          exact Real.rpow_nonneg hu.1 θ
        · exact (rpow_continuousOn hθ).aestronglyMeasurable measurableSet_Icc
    _ = (∑ k ∈ Finset.range (m + 1), (w k).toNNReal •
          ENNReal.ofReal (((k : ℝ) / m) ^ θ)).toReal := by
        congr 1
        rw [hrestr, MeasureTheory.lintegral_finsetSum_measure]
        apply Finset.sum_congr rfl
        intro k _
        rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_dirac]
    _ = ∑ k ∈ Finset.range (m + 1), w k * ((k : ℝ) / m) ^ θ := by
        rw [ENNReal.toReal_sum]
        · apply Finset.sum_congr rfl
          intro k _
          rw [ENNReal.toReal_smul, ENNReal.toReal_ofReal
            (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) θ),
            NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hw k)]
        · intro k _
          rw [ENNReal.smul_def, smul_eq_mul]
          exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top

/-- The `u^θ` integral against the base-`x` approximant measure is the
Post–Widder node sum of the CONV-LAPCONV statement. -/
theorem eval_rpow (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f)
    (x : ℝ) (hx : 0 < x) (θ : ℝ) (hθ : 0 < θ) (m : ℕ) :
    ∫ u in Set.Icc (0 : ℝ) 1, u ^ θ ∂(pwMuX f x m)
      = ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
          (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
            f (x + (k : ℝ) + (i : ℝ)))) * ((k : ℝ) / m) ^ θ := by
  have hw : ∀ k, 0 ≤ (m.choose k : ℝ) *
      (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
        f (x + (k : ℝ) + (i : ℝ))) := by
    intro k
    have hd : (0 : ℝ) ≤ ∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i *
        ((m - k).choose i : ℝ) * f (x + (k : ℝ) + (i : ℝ)) := by
      have h := hausdorff_hyp_gen f hf x 1 hx one_pos (m - k) k
      refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      congr 1
      congr 1
      push_cast
      ring
    exact mul_nonneg (Nat.cast_nonneg _) hd
  exact eval_rpow_aux m _ hw θ hθ

/-- Weak convergence at a general base point `x > 0` (the CONV-WEAK
argument with the base point freed): the base-`x` Post–Widder approximant
measures converge against every continuous integrand on `Icc 0 1` to the
B2 representing measure of the sequence `k ↦ f (x + k)`. -/
theorem weak_gen (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f)
    (x : ℝ) (hx : 0 < x) (γ : Measure ℝ)
    (hγ0 : γ (Set.Icc 0 1)ᶜ = 0) (hγfin : IsFiniteMeasure γ)
    (hmom : ∀ k : ℕ, f (x + (k : ℝ)) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun m => ∫ u in Set.Icc (0 : ℝ) 1, g u ∂(pwMuX f x m)) atTop
      (𝓝 (∫ u in Set.Icc (0 : ℝ) 1, g u ∂γ)) := by
  haveI := hγfin
  have hH : ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) *
      f (x + ((k + i : ℕ) : ℝ)) := by
    intro j k
    have h := hausdorff_hyp_gen f hf x 1 hx one_pos j k
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    congr 1
    congr 1
    rw [mul_one]
  -- B2-W2 data for a k = f (x + k), transported to pwMuX.
  obtain ⟨hsupp', hmass', hmomT'⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentTendsto
      (fun k => f (x + (k : ℝ))) hH
  have hsupp : ∀ m, pwMuX f x m (Set.Icc 0 1)ᶜ = 0 := by
    intro m
    rw [pwMuX_eq]
    exact hsupp' m
  have hmass : ∀ m, pwMuX f x m Set.univ = (f x).toNNReal := by
    intro m
    rw [pwMuX_eq]
    have h := hmass' m
    simpa using h
  have hmomT : ∀ j : ℕ, Tendsto (fun m => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(pwMuX f x m))
      atTop (𝓝 (f (x + (j : ℝ)))) := by
    intro j
    have h2 : Tendsto (fun n => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i *
            ((n - k).choose i : ℝ) * f (x + ((k + i : ℕ) : ℝ)))).toNNReal •
          Measure.dirac ((k : ℝ) / n))) atTop (𝓝 (f (x + (j : ℝ)))) := hmomT' j
    have hfun : (fun n => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i *
            ((n - k).choose i : ℝ) * f (x + ((k + i : ℕ) : ℝ)))).toNNReal •
          Measure.dirac ((k : ℝ) / n)))
        = (fun n => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(pwMuX f x n)) :=
      funext fun n => by rw [pwMuX_eq]
    rw [hfun] at h2
    exact h2
  have hfx : 0 ≤ f x := by
    have h := hH 0 0
    simpa using h
  have hfin : ∀ m, IsFiniteMeasure (pwMuX f x m) :=
    fun m => ⟨by rw [hmass m]; exact ENNReal.coe_lt_top⟩
  -- Mass bounds.
  have hγreal : 0 ≤ γ.real Set.univ := ENNReal.toReal_nonneg
  set B : ℝ := f x + γ.real Set.univ with hBdef
  have hB0 : 0 ≤ B := add_nonneg hfx hγreal
  have hmassbound : ∀ m, (pwMuX f x m).real Set.univ ≤ B := by
    intro m
    have h1 : (pwMuX f x m).real Set.univ = f x := by
      rw [MeasureTheory.measureReal_def, hmass m]
      simp [hfx]
    rw [h1]
    exact le_add_of_nonneg_right hγreal
  have hγbound : γ.real Set.univ ≤ B := le_add_of_nonneg_left hfx
  -- Polynomial integrals converge (moment convergence + linearity).
  have hpoly : ∀ p : ℝ[X], Tendsto
      (fun m => ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMuX f x m)) atTop
      (𝓝 (∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ)) := by
    intro p
    have htarget := poly_integral p γ
    have hfun : (fun m => ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMuX f x m))
        = (fun m => ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j *
            ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(pwMuX f x m)) :=
      funext fun m => by
        haveI := hfin m
        exact poly_integral p (pwMuX f x m)
    rw [hfun, htarget]
    apply tendsto_finsetSum
    intro j _
    have hmj : Tendsto (fun m => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(pwMuX f x m))
        atTop (𝓝 (∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂γ)) := by
      have h := hmomT j
      rwa [hmom j] at h
    exact hmj.const_mul (p.coeff j)
  -- Boundedness of g on Icc 0 1 (for the integrability side conditions).
  obtain ⟨Cg, hCg⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hg
  -- The main ε-argument.
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ0 : (0 : ℝ) < ε / (4 * (B + 1)) := by
    apply div_pos hε
    linarith
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg
    (ε / (4 * (B + 1))) hδ0
  set δ : ℝ := ε / (4 * (B + 1)) with hδdef
  have hδ0' : 0 < δ := hδ0
  -- Boundedness of p.eval on Icc 0 1.
  obtain ⟨Cp, hCp⟩ : ∃ C : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖p.eval u‖ ≤ C :=
    IsCompact.exists_bound_of_continuousOn isCompact_Icc p.continuous.continuousOn
  -- Error-term bound, uniform over the two measures.
  have herr : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 →
      ν.real Set.univ ≤ B →
      ‖∫ u in Set.Icc (0 : ℝ) 1, g u ∂ν - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ν‖
        ≤ δ * B := by
    intro ν hνfin hν0 hνB
    haveI := hνfin
    have hsub : ∫ u in Set.Icc (0 : ℝ) 1, g u ∂ν
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ν
        = ∫ u in Set.Icc (0 : ℝ) 1, (g u - p.eval u) ∂ν := by
      rw [← integral_sub]
      · exact intOn_of_continuous_bounded hg |Cg| (abs_nonneg _)
          (fun u hu => le_trans (hCg u hu) (le_abs_self _))
      · exact intOn_of_continuous_bounded p.continuous.continuousOn |Cp| (abs_nonneg _)
          (fun u hu => le_trans (hCp u hu) (le_abs_self _))
    rw [hsub]
    haveI : IsFiniteMeasure (ν.restrict (Set.Icc 0 1)) :=
      isFiniteMeasure_of_le ν Measure.restrict_le_self
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := ν.restrict (Set.Icc 0 1)) (f := fun u => g u - p.eval u) (C := δ) (by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact le_of_lt (hp u hu))
    refine hnorm.trans ?_
    have hreal : (ν.restrict (Set.Icc 0 1)).real Set.univ ≤ ν.real Set.univ := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
        Measure.restrict_apply_univ]
      exact (ENNReal.toReal_le_toReal
        (ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
          hνfin.measure_univ_lt_top))
        (ne_of_lt hνfin.measure_univ_lt_top)).2 (measure_mono (Set.subset_univ _))
    exact mul_le_mul_of_nonneg_left (hreal.trans hνB) (le_of_lt hδ0')
  -- Assemble.
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hpoly p)) (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  have hm := hN m hm
  haveI := hfin m
  have hsplit : ∫ u in Set.Icc (0 : ℝ) 1, g u ∂(pwMuX f x m)
        - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂γ
      = (∫ u in Set.Icc (0 : ℝ) 1, g u ∂(pwMuX f x m)
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMuX f x m))
        + (∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMuX f x m)
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ)
        + (∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ
          - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂γ) := by ring
  have hδB : δ * B < ε / 4 := by
    rw [hδdef]
    have hB1 : (0 : ℝ) < B + 1 := by linarith
    have h1 : ε / (4 * (B + 1)) * B = ε * B / (4 * (B + 1)) := by ring
    rw [h1, div_lt_iff₀ (by linarith : (0 : ℝ) < 4 * (B + 1))]
    have h2 : ε / 4 * (4 * (B + 1)) = ε * (B + 1) := by ring
    rw [h2]
    exact mul_lt_mul_of_pos_left (by linarith) hε
  rw [dist_eq_norm, hsplit]
  calc ‖(∫ u in Set.Icc (0 : ℝ) 1, g u ∂(pwMuX f x m)
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMuX f x m))
        + (∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMuX f x m)
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ)
        + (∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ
          - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂γ)‖
      ≤ ‖∫ u in Set.Icc (0 : ℝ) 1, g u ∂(pwMuX f x m)
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMuX f x m)‖
        + ‖∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMuX f x m)
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ‖
        + ‖∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ
          - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂γ‖ := by
        refine le_trans (norm_add_le _ _) (add_le_add_left (norm_add_le _ _) _)
    _ ≤ δ * B + ‖∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMuX f x m)
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ‖ + δ * B := by
        apply add_le_add
        · exact add_le_add_left (herr (pwMuX f x m) (hsupp m) (hmassbound m)) _
        · rw [norm_sub_rev]
          exact herr γ hγ0 hγbound
    _ < ε := by
        have hmid : ‖∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMuX f x m)
            - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ‖ < ε / 2 := by
          rwa [dist_eq_norm] at hm
        linarith

/-- A measure supported on `Icc 0 1` whose zeroth moment is a positive
real `c` is finite: its `Icc` mass has `toReal = c ≠ 0`, hence is `< ⊤`,
and the support clause promotes this to the whole space. -/
theorem finite_of_moments {ν : Measure ℝ} (hν0 : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {c : ℝ} (hmom0 : c = ∫ u in Set.Icc (0 : ℝ) 1, u ^ 0 ∂ν) (hc : 0 < c) :
    IsFiniteMeasure ν := by
  have hIcc : ν (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
    intro htop
    have h2 : ∫ u in Set.Icc (0 : ℝ) 1, u ^ 0 ∂ν = ν.real (Set.Icc (0 : ℝ) 1) := by
      simp only [pow_zero]
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    have h3 : ν.real (Set.Icc (0 : ℝ) 1) = 0 := by
      rw [MeasureTheory.measureReal_def, htop]
      exact ENNReal.toReal_top
    have hc0 : c = 0 := hmom0.trans (h2.trans h3)
    linarith
  refine ⟨?_⟩
  calc ν Set.univ ≤ ν (Set.Icc 0 1) + ν (Set.Icc 0 1)ᶜ :=
        (measure_mono (by simp)).trans (measure_union_le _ _)
    _ = ν (Set.Icc 0 1) := by rw [hν0, add_zero]
    _ < ⊤ := lt_top_iff_ne_top.2 hIcc

/- Identification at rational exponents: for `γ` the B2 representing
measure of `k ↦ f (x + k)`, `∫ u^(p/q) dγ = f (x + p/q)`. The bridge is
B2 applied to the step-`1/q` sequence: its measure `ν` and `γ` have the
same polynomial integrals (via `u ↦ u^q` on `ν`'s side), and Weierstrass
approximation of `u^(p/q)` on `[0, 1]` closes the identification, since
`(u^q)^(p/q) = u^p` and `∫ u^p dν = f (x + p/q)`. -/

namespace Gamma0Aux

/-- Integrability on `Icc 0 1` of a continuous, pointwise-bounded function
against a finite measure (CONV-WEAK / CONV-INT1 pattern). -/
theorem intOn_of_continuous_bounded {ν : Measure ℝ} [IsFiniteMeasure ν]
    {h : ℝ → ℝ} (hcont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖h u‖ ≤ C) :
    IntegrableOn h (Set.Icc 0 1) ν := by
  haveI : IsFiniteMeasure (ν.restrict (Set.Icc 0 1)) :=
    isFiniteMeasure_of_le ν Measure.restrict_le_self
  apply MeasureTheory.Integrable.mono' (integrable_const C)
  · exact hcont.aestronglyMeasurable measurableSet_Icc
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
    exact hC u hu

/-- The integral of a polynomial against a finite measure is the
coefficient-weighted sum of the moment integrals (CONV-WEAK pattern). -/
theorem poly_integral (p : ℝ[X]) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ν
      = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j *
        ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂ν := by
  have hexp : (fun u : ℝ => p.eval u)
      = (fun u : ℝ => ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * u ^ j) :=
    funext fun u => Polynomial.eval_eq_sum_range u
  rw [hexp, integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
  · intro j _
    apply intOn_of_continuous_bounded
      (ν := ν) (C := |p.coeff j|)
    · exact (continuous_const.mul (continuous_pow j)).continuousOn
    · exact abs_nonneg _
    · intro u hu
      obtain ⟨hu0, hu1⟩ := Set.mem_Icc.1 hu
      have h1 : ‖p.coeff j * u ^ j‖ = |p.coeff j| * u ^ j := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg hu0 j)]
      rw [h1]
      calc |p.coeff j| * u ^ j ≤ |p.coeff j| * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hu0 hu1) (abs_nonneg _)
        _ = |p.coeff j| := mul_one _

/-- Two finite measures with the same moments on `[0,1]` integrate every
function continuous on `[0,1]` equally (Weierstrass approximation). -/
theorem integral_eq_of_moments_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmom : ∀ k : ℕ, ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂μ
      = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂ν)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    ∫ u in Set.Icc (0 : ℝ) 1, g u ∂μ = ∫ u in Set.Icc (0 : ℝ) 1, g u ∂ν := by
  obtain ⟨Cg, hCg⟩ : ∃ C : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖g u‖ ≤ C :=
    IsCompact.exists_bound_of_continuousOn isCompact_Icc hg
  have hpoly : ∀ p : ℝ[X], ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂μ
      = ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ν := by
    intro p
    rw [poly_integral p μ, poly_integral p ν]
    exact Finset.sum_congr rfl (fun j _ => by rw [hmom j])
  have herr : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ] (p : ℝ[X]) (δ : ℝ), 0 ≤ δ →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ‖g u - p.eval u‖ ≤ δ) →
      ‖∫ u in Set.Icc (0 : ℝ) 1, g u ∂ρ
        - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ρ‖ ≤ δ * ρ.real Set.univ := by
    intro ρ hρ p δ hδ0 hpδ
    haveI := hρ
    obtain ⟨Cp, hCp⟩ : ∃ C : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖p.eval u‖ ≤ C :=
      IsCompact.exists_bound_of_continuousOn isCompact_Icc p.continuous.continuousOn
    have hsub : ∫ u in Set.Icc (0 : ℝ) 1, g u ∂ρ
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ρ
        = ∫ u in Set.Icc (0 : ℝ) 1, (g u - p.eval u) ∂ρ := by
      rw [← integral_sub]
      · exact intOn_of_continuous_bounded hg (max Cg 0) (le_max_right _ _)
          (fun u hu => le_trans (hCg u hu) (le_max_left _ _))
      · exact intOn_of_continuous_bounded p.continuous.continuousOn (max Cp 0)
          (le_max_right _ _) (fun u hu => le_trans (hCp u hu) (le_max_left _ _))
    rw [hsub]
    haveI : IsFiniteMeasure (ρ.restrict (Set.Icc 0 1)) :=
      isFiniteMeasure_of_le ρ Measure.restrict_le_self
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := ρ.restrict (Set.Icc 0 1)) (f := fun u => g u - p.eval u) (C := δ) (by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
      exact hpδ u hu)
    refine hnorm.trans ?_
    have hreal : (ρ.restrict (Set.Icc 0 1)).real Set.univ ≤ ρ.real Set.univ := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
        Measure.restrict_apply_univ]
      exact (ENNReal.toReal_le_toReal
        (ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
          hρ.measure_univ_lt_top))
        (ne_of_lt hρ.measure_univ_lt_top)).2 (measure_mono (Set.subset_univ _))
    exact mul_le_mul_of_nonneg_left hreal hδ0
  set M : ℝ := μ.real Set.univ + ν.real Set.univ with hM
  have hMnn : 0 ≤ M := by
    rw [hM]; exact add_nonneg MeasureTheory.measureReal_nonneg
      MeasureTheory.measureReal_nonneg
  have hclose : ∀ ε : ℝ, 0 < ε →
      ‖∫ u in Set.Icc (0 : ℝ) 1, g u ∂μ
        - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂ν‖ ≤ ε := by
    intro ε hε
    have hδ0 : (0 : ℝ) < ε / (2 * (M + 1)) := by
      apply div_pos hε
      linarith
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg
      (ε / (2 * (M + 1))) hδ0
    set δ : ℝ := ε / (2 * (M + 1)) with hδdef
    have hpδ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖g u - p.eval u‖ ≤ δ :=
      fun u hu => le_of_lt (by rw [norm_sub_rev]; exact hp u hu)
    have hμM : μ.real Set.univ ≤ M := by
      rw [hM]
      exact le_add_of_nonneg_right MeasureTheory.measureReal_nonneg
    have hνM : ν.real Set.univ ≤ M := by
      rw [hM]
      exact le_add_of_nonneg_left MeasureTheory.measureReal_nonneg
    have h1 := (herr μ p δ hδ0.le hpδ).trans
      (mul_le_mul_of_nonneg_left hμM hδ0.le)
    have h2 := (herr ν p δ hδ0.le hpδ).trans
      (mul_le_mul_of_nonneg_left hνM hδ0.le)
    calc ‖∫ u in Set.Icc (0 : ℝ) 1, g u ∂μ
          - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂ν‖
        = ‖(∫ u in Set.Icc (0 : ℝ) 1, g u ∂μ
            - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂μ)
          + (∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ν
            - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂ν)‖ := by
          rw [hpoly p]; congr 1; ring
      _ ≤ ‖∫ u in Set.Icc (0 : ℝ) 1, g u ∂μ
            - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂μ‖
          + ‖∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ν
            - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂ν‖ := norm_add_le _ _
      _ ≤ δ * M + δ * M := by
          apply add_le_add h1
          rwa [norm_sub_rev] at h2
      _ = δ * M + δ * M := rfl
      _ ≤ ε / 2 + ε / 2 := by
          have hδM : δ * M ≤ ε / 2 := by
            rw [hδdef, div_mul_eq_mul_div, div_le_iff₀
              (by linarith : (0 : ℝ) < 2 * (M + 1))]
            calc ε * M ≤ ε * (M + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) hε.le
              _ = ε / 2 * (2 * (M + 1)) := by ring
          exact add_le_add hδM hδM
      _ = ε := by ring
  have habs : ‖∫ u in Set.Icc (0 : ℝ) 1, g u ∂μ
      - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂ν‖ ≤ 0 :=
    le_of_forall_pos_le_add (fun ε hε => by
      have h := hclose ε hε; linarith)
  rw [norm_le_zero_iff, sub_eq_zero] at habs
  exact habs

/-- The atom at `0` of a finite measure is determined by its moments on
`[0, 1]`: test against `fun j u => max 0 (1 - j * u) ↓ 1_{{0}}` and use
dominated convergence. -/
theorem atom_zero_eq_of_moments_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmom : ∀ k : ℕ, ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂μ
      = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂ν) :
    μ {0} = ν {0} := by
  have hint : ∀ j : ℕ, ∫ u in Set.Icc (0 : ℝ) 1, (max 0 (1 - (j : ℝ) * u)) ∂μ
      = ∫ u in Set.Icc (0 : ℝ) 1, (max 0 (1 - (j : ℝ) * u)) ∂ν :=
    fun j => integral_eq_of_moments_eq hmom
      (continuous_const.max (continuous_const.sub
        (continuous_const.mul continuous_id))).continuousOn
  have hlim : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
      Tendsto (fun j : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, (max 0 (1 - (j : ℝ) * u)) ∂ρ)
        atTop (𝓝 (ρ.real {0})) := by
    intro ρ hρ
    haveI := hρ
    haveI : IsFiniteMeasure (ρ.restrict (Set.Icc (0 : ℝ) 1)) :=
      isFiniteMeasure_of_le ρ Measure.restrict_le_self
    have hInt : ∫ u, Set.indicator {0} (fun _ => (1 : ℝ)) u
          ∂(ρ.restrict (Set.Icc (0 : ℝ) 1)) = ρ.real {0} := by
      rw [MeasureTheory.integral_indicator_const (1 : ℝ) (measurableSet_singleton 0)]
      have hset : (ρ.restrict (Set.Icc (0 : ℝ) 1)) {0} = ρ {0} := by
        rw [Measure.restrict_apply (measurableSet_singleton 0),
          Set.inter_eq_left.2 (Set.singleton_subset_iff.2
            (Set.mem_Icc.2 ⟨le_refl 0, zero_le_one⟩))]
      rw [MeasureTheory.measureReal_def, hset, MeasureTheory.measureReal_def,
        smul_eq_mul, mul_one]
    rw [← hInt]
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro j
      exact (continuous_const.max (continuous_const.sub
        (continuous_const.mul continuous_id))).aestronglyMeasurable
    · exact integrable_const 1
    · intro j
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
      obtain ⟨hu0, hu1⟩ := Set.mem_Icc.1 hu
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      refine max_le (by norm_num) ?_
      have hju : (0 : ℝ) ≤ (j : ℝ) * u := mul_nonneg (Nat.cast_nonneg j) hu0
      linarith
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
      obtain ⟨hu0, hu1⟩ := Set.mem_Icc.1 hu
      by_cases hu0' : u = 0
      · subst hu0'
        rw [Set.indicator_of_mem (Set.mem_singleton 0)]
        have hconst : (fun j : ℕ => max (0 : ℝ) (1 - (j : ℝ) * 0)) = fun _ => (1 : ℝ) := by
          funext j; simp
        rw [hconst]
        exact tendsto_const_nhds
      · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0')
        rw [Set.indicator_of_notMem (by simpa using hu0')]
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / u)
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        show ∀ᶠ j : ℕ in atTop, (0 : ℝ) = max 0 (1 - (j : ℝ) * u)
        rw [Filter.eventually_atTop]
        refine ⟨N, fun j hj => ?_⟩
        have hjR : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        have hju : (1 : ℝ) < (j : ℝ) * u := by
          calc (1 : ℝ) = (1 / u) * u := (div_mul_cancel₀ 1 (ne_of_gt hupos)).symm
            _ < (j : ℝ) * u :=
                mul_lt_mul_of_pos_right (lt_of_lt_of_le hN hjR) hupos
        exact (max_eq_left (by linarith : (1 : ℝ) - (j : ℝ) * u ≤ 0)).symm
  have hlimμ := hlim μ
  have hlimν := hlim ν
  rw [show (fun j : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, (max 0 (1 - (j : ℝ) * u)) ∂μ)
      = (fun j : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, (max 0 (1 - (j : ℝ) * u)) ∂ν)
      from funext hint] at hlimμ
  have hrealeq : μ.real {0} = ν.real {0} := tendsto_nhds_unique hlimμ hlimν
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def] at hrealeq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).1 hrealeq

/-- `deriv` of a `ContDiffOn` function on `Ioi 0` is again `ContDiffOn`
(KEY-SHIFT's lemma, reproved). -/
theorem contDiffOn_deriv_Ioi' {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (deriv g) (Set.Ioi 0) := by
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ g (Set.Ioi 0)) (Set.Ioi 0) :=
    hg.fderivWithin (uniqueDiffOn_Ioi 0) (by simp)
  have happ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fderivWithin ℝ g (Set.Ioi 0) x 1)
      (Set.Ioi 0) :=
    hfd.clm_apply contDiffOn_const
  refine happ.congr (fun x hx => ?_)
  rw [← derivWithin_of_isOpen isOpen_Ioi hx]
  rfl

/-- Every iterated derivative of a `ContDiffOn` function on `Ioi 0` is
again `ContDiffOn` there. -/
theorem contDiffOn_iteratedDeriv' {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0)) :
    ∀ n : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDeriv n g) (Set.Ioi 0) := by
  intro n
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hg
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact contDiffOn_deriv_Ioi' ih

/-- For a completely monotone `f`, `-deriv f` is antitone on `Ioi 0`
(the integral of `iteratedDeriv 2 f ≥ 0`). -/
theorem neg_deriv_antitone {f : ℝ → ℝ}
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) :
    AntitoneOn (fun x => -deriv f x) (Set.Ioi 0) := by
  have hcd1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv f) (Set.Ioi 0) := by
    have h := contDiffOn_iteratedDeriv' hf.1 1
    rwa [iteratedDeriv_one] at h
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  show -deriv f y ≤ -deriv f x
  rcases eq_or_lt_of_le hxy with h | h
  · subst h; exact le_refl _
  · have hsub : Set.uIcc x y ⊆ Set.Ioi 0 := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ht | ht <;> exact Set.mem_Ioi.2 (by linarith [ht.1, hx0])
    have hderiv2 : ∀ t : ℝ, deriv (deriv f) t = iteratedDeriv 2 f t := by
      intro t
      have h2 : iteratedDeriv 2 f = deriv (iteratedDeriv 1 f) := iteratedDeriv_succ
      rw [h2, iteratedDeriv_one]
    have hFTC : deriv f y - deriv f x = ∫ t in x..y, iteratedDeriv 2 f t := by
      have e1 : ∫ t in x..y, deriv (deriv f) t = deriv f y - deriv f x :=
        intervalIntegral.integral_deriv_eq_sub
          (fun t ht => (hcd1.differentiableOn (by simp)).differentiableAt
            (isOpen_Ioi.mem_nhds (hsub ht)))
          (by
            have e : deriv (deriv f) = iteratedDeriv 2 f := funext hderiv2
            rw [e]
            exact ((contDiffOn_iteratedDeriv' hf.1 2).continuousOn.mono hsub).intervalIntegrable)
      rw [← e1]
      apply intervalIntegral.integral_congr
      intro t _
      exact hderiv2 t
    have hnn : 0 ≤ ∫ t in x..y, iteratedDeriv 2 f t := by
      apply intervalIntegral.integral_nonneg h.le
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1, hx0]
      have h2 := hf.2 2 t ht0
      have hsq : (-1 : ℝ) ^ 2 = 1 := by norm_num
      rwa [hsq, one_mul] at h2
    linarith [hFTC, hnn]

end Gamma0Aux

-- ==== CONV-SMALLX new material below ====

/-- The base-`1` Post–Widder weights of `f` (the weights of `pwMuX f 1 m`). -/
def w1 (f : ℝ → ℝ) (m k : ℕ) : ℝ :=
  (m.choose k : ℝ) * (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
    f (1 + (k : ℝ) + (i : ℝ)))

theorem pwMuX_one (f : ℝ → ℝ) (m : ℕ) :
    pwMuX f 1 m = ∑ k ∈ Finset.range (m + 1), (w1 f m k).toNNReal •
      Measure.dirac ((k : ℝ) / m) := rfl

/-- Nonnegativity of the base-`1` weights (KEY-SHIFT positivity at step `1`,
via the general-base Hausdorff positivity `hausdorff_hyp_gen`). -/
theorem w1_nonneg (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) (m k : ℕ) :
    0 ≤ w1 f m k := by
  have hd : (0 : ℝ) ≤ ∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i *
      ((m - k).choose i : ℝ) * f (1 + (k : ℝ) + (i : ℝ)) := by
    have h := hausdorff_hyp_gen f hf 1 1 one_pos one_pos (m - k) k
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    congr 1
    congr 1
    push_cast
    ring
  exact mul_nonneg (Nat.cast_nonneg _) hd

/-- `f` is nonnegative on `Ioi 0` (the `n = 0` sign condition). -/
theorem cm_nonneg {f : ℝ → ℝ}
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) :
    ∀ x : ℝ, 0 < x → 0 ≤ f x := by
  intro x hx
  have h := hf.2 0 x hx
  simpa [iteratedDeriv_zero] using h

/-- A completely monotone `f` is antitone on `Ioi 0`. -/
theorem cm_antitone {f : ℝ → ℝ}
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) :
    AntitoneOn f (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) hf.1.continuousOn
  · intro x hx
    rw [interior_Ioi] at hx ⊢
    exact ((hf.1.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioi.mem_nhds hx)).differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have h1 := hf.2 1 x hx
    rw [iteratedDeriv_one] at h1
    have h2 : (-1 : ℝ) ^ 1 * deriv f x = - deriv f x := by ring
    rw [h2] at h1
    linarith

/-- Restricting the finite Dirac sum to `Ioc 0 1` replaces each Dirac mass
by `0` at nodes outside the interval (the `gamma_restrict_Icc` calculus
with `Ioc` in place of `Icc`). -/
theorem gamma_restrict_Ioc (m : ℕ) (w : ℕ → ℝ) :
    (∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m)).restrict
        (Set.Ioc 0 1)
      = ∑ k ∈ Finset.range (m + 1), (w k).toNNReal •
          (if ((k : ℝ) / m) ∈ Set.Ioc (0 : ℝ) 1 then Measure.dirac ((k : ℝ) / m) else 0) := by
  classical
  ext s hs
  rw [MeasureTheory.Measure.restrict_apply hs, MeasureTheory.Measure.finsetSum_apply,
    MeasureTheory.Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hak : ((k : ℝ) / m) ∈ Set.Ioc (0 : ℝ) 1
  · rw [if_pos hak, MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.dirac_apply, MeasureTheory.Measure.dirac_apply]
    by_cases has : ((k : ℝ) / m) ∈ s
    · rw [Set.indicator_of_mem (Set.mem_inter has hak), Set.indicator_of_mem has]
    · rw [Set.indicator_of_notMem (fun h => has h.1), Set.indicator_of_notMem has]
  · rw [if_neg hak, MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.dirac_apply, Set.indicator_of_notMem (fun h => hak h.2)]
    simp

/-- Node evaluation over `Ioc 0 1` for a general integrand that is
nonnegative on `Ioc 0 1` (the CONV-NODESUM lintegral route over `Ioc`;
no integrability hypothesis — the identity is junk-safe). -/
theorem eval_Ioc_aux (m : ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (φ : ℝ → ℝ)
    (hφnn : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ φ u)
    (hφsm : AEStronglyMeasurable φ
      ((∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m)).restrict
        (Set.Ioc 0 1))) :
    ∫ u in Set.Ioc (0 : ℝ) 1, φ u
        ∂(∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m))
      = ∑ k ∈ Finset.range (m + 1), w k *
          (if ((k : ℝ) / m) ∈ Set.Ioc (0 : ℝ) 1 then φ ((k : ℝ) / m) else 0) := by
  classical
  calc ∫ u in Set.Ioc (0 : ℝ) 1, φ u
          ∂(∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m))
      = (∫⁻ u, ENNReal.ofReal (φ u)
          ∂((∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m)).restrict
            (Set.Ioc 0 1))).toReal := by
        apply MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
          exact hφnn u hu
        · exact hφsm
    _ = (∑ k ∈ Finset.range (m + 1), (w k).toNNReal •
          (∫⁻ u, ENNReal.ofReal (φ u)
            ∂(if ((k : ℝ) / m) ∈ Set.Ioc (0 : ℝ) 1 then Measure.dirac ((k : ℝ) / m)
              else 0))).toReal := by
        congr 1
        rw [gamma_restrict_Ioc, MeasureTheory.lintegral_finsetSum_measure]
        apply Finset.sum_congr rfl
        intro k _
        rw [MeasureTheory.lintegral_smul_measure]
    _ = ∑ k ∈ Finset.range (m + 1), w k *
          (if ((k : ℝ) / m) ∈ Set.Ioc (0 : ℝ) 1 then φ ((k : ℝ) / m) else 0) := by
        rw [ENNReal.toReal_sum]
        · apply Finset.sum_congr rfl
          intro k _
          by_cases hk : ((k : ℝ) / m) ∈ Set.Ioc (0 : ℝ) 1
          · rw [if_pos hk, if_pos hk, MeasureTheory.lintegral_dirac,
              ENNReal.toReal_smul, ENNReal.toReal_ofReal (hφnn _ hk), NNReal.smul_def,
              smul_eq_mul, Real.coe_toNNReal _ (hw k)]
          · rw [if_neg hk, if_neg hk]
            simp
        · intro k _
          by_cases hk : ((k : ℝ) / m) ∈ Set.Ioc (0 : ℝ) 1
          · rw [if_pos hk, MeasureTheory.lintegral_dirac, ENNReal.smul_def, smul_eq_mul]
            exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
          · rw [if_neg hk]
            simp

/-- Node evaluation over `Ioc 0 1` for the power integrand `u ^ s`,
`s ≠ 0`: the `k = 0` node contributes `0` on both sides. -/
theorem eval_Ioc_rpow (m : ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (s : ℝ) (hs : s ≠ 0) :
    ∫ u in Set.Ioc (0 : ℝ) 1, u ^ s
        ∂(∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m))
      = ∑ k ∈ Finset.range (m + 1), w k * ((k : ℝ) / m) ^ s := by
  have hsm : AEStronglyMeasurable (fun u : ℝ => u ^ s)
      ((∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m)).restrict
        (Set.Ioc 0 1)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    intro u hu
    exact (Real.continuousAt_rpow_const u s (Or.inl (ne_of_gt hu.1))).continuousWithinAt
  rw [eval_Ioc_aux m w hw _ (fun u hu => Real.rpow_nonneg hu.1.le s) hsm]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  by_cases hk0 : k = 0
  · subst hk0
    rw [Nat.cast_zero, zero_div, if_neg (by simp), Real.zero_rpow hs, mul_zero]
  · have hmpos : (0 : ℝ) < (m : ℝ) :=
      Nat.cast_pos.2 (lt_of_lt_of_le (Nat.pos_of_ne_zero hk0) hkm)
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)
    have hnode : ((k : ℝ) / m) ∈ Set.Ioc (0 : ℝ) 1 := by
      constructor
      · exact div_pos hkpos hmpos
      · rw [div_le_iff₀ hmpos, one_mul]
        exact Nat.cast_le.2 hkm
    rw [if_pos hnode]

/-- The atom deficit `D_m = w1 f m 0` tends to `0`: it equals
`∫ (1 - u) ^ m dγ`, and `(1 - u) ^ m → 0` γ-a.e. on `Icc 0 1` since
`γ {0} = 0` (CONV-GAMMA0). -/
theorem Dm_tendsto (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) (γ : Measure ℝ)
    (hγ0 : γ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hγfin : IsFiniteMeasure γ)
    (hmom : ∀ k : ℕ, f ((k : ℝ) + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ)
    (hγatom : γ {0} = 0) :
    Tendsto (fun m : ℕ => w1 f m 0) atTop (𝓝 0) := by
  haveI := hγfin
  have hDm : ∀ m : ℕ, w1 f m 0 = ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ m ∂γ := by
    intro m
    have hexp : ∀ u : ℝ, (1 - u) ^ m
        = ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) * (-1) ^ i) * u ^ i := by
      intro u
      have h := add_pow (-u) (1 : ℝ) m
      rw [show (-u) + 1 = 1 - u by ring] at h
      rw [h]
      apply Finset.sum_congr rfl
      intro i _
      have hneg : (-u) ^ i = (-1) ^ i * u ^ i := by
        rw [← mul_pow, neg_one_mul]
      rw [hneg, one_pow, mul_one]
      ring
    have hInt : ∀ i : ℕ, IntegrableOn (fun u : ℝ => ((m.choose i : ℝ) * (-1) ^ i) * u ^ i)
        (Set.Icc (0 : ℝ) 1) γ := by
      intro i
      apply intOn_of_continuous_bounded _ ((m.choose i : ℝ)) (Nat.cast_nonneg _)
      · intro u hu
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
        have hu1 : |u| ≤ 1 := by
          rw [abs_of_nonneg hu.1]
          exact hu.2
        calc (m.choose i : ℝ) * |u| ^ i ≤ (m.choose i : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg u) hu1) (Nat.cast_nonneg _)
          _ = (m.choose i : ℝ) := by simp
      · fun_prop
    have hsum : ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ m ∂γ
        = ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) * (-1) ^ i) * f ((i : ℝ) + 1) := by
      have hEq : (fun u => (1 - u) ^ m) =ᵐ[γ.restrict (Set.Icc (0 : ℝ) 1)]
          (fun u => ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) * (-1) ^ i) * u ^ i) := by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu using hexp u
      rw [MeasureTheory.integral_congr_ae hEq]
      rw [MeasureTheory.integral_finsetSum _ (fun i _ => hInt i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [MeasureTheory.integral_const_mul, ← hmom i]
    rw [hsum]
    simp only [w1, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, one_mul,
      zero_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm ((i : ℝ)) 1]
    ring
  have hfin_restr : IsFiniteMeasure (γ.restrict (Set.Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_of_le γ Measure.restrict_le_self
  have hT : Tendsto (fun m : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ m ∂γ) atTop
      (𝓝 (∫ u in Set.Icc (0 : ℝ) 1, (0 : ℝ) ∂γ)) := by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro n
      exact (by fun_prop : Continuous fun u : ℝ => (1 - u) ^ n).aestronglyMeasurable
    · exact integrable_const 1
    · intro n
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs, abs_pow]
      have hu1 : |1 - u| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
        linarith [hu.1]
      exact pow_le_one₀ (abs_nonneg _) hu1
    · have hne : ∀ᵐ u ∂γ, u ≠ 0 := by
        rw [MeasureTheory.ae_iff]
        have hset : {u : ℝ | ¬ u ≠ 0} = {0} := by
          ext u
          simp
        rw [hset]
        exact hγatom
      have hne' : ∀ᵐ u ∂(γ.restrict (Set.Icc (0 : ℝ) 1)), u ≠ 0 := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hne] with u hu _ using hu
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc, hne'] with u hu hu0
      have hu0' : (0 : ℝ) < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)
        (by linarith [hu0'] : 1 - u < 1)
  rw [MeasureTheory.integral_zero] at hT
  exact Filter.Tendsto.congr (fun m => (hDm m).symm) hT

/-- Mellin identification for the *given* measure at exponents `y > 1`:
`f y = ∫ u ^ (y - 1) dγ` over `Ioc 0 1`. The node sums converge to `f y`
by CONV-LAPCONV at base `1`, and to the integral by weak convergence
(CONV-WEAK's argument at base `1`, i.e. `weak_gen`). -/
theorem mellin_gt_one (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) (γ : Measure ℝ)
    (hγ0 : γ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hγfin : IsFiniteMeasure γ)
    (hmom : ∀ k : ℕ, f ((k : ℝ) + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ)
    (hγatom : γ {0} = 0) (y : ℝ) (hy : 1 < y) :
    f y = ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (y - 1) ∂γ := by
  haveI := hγfin
  have hmom' : ∀ k : ℕ, f (1 + (k : ℝ)) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ := by
    intro k
    have h := hmom k
    rwa [add_comm ((k : ℝ)) 1] at h
  have hS : Tendsto (fun m : ℕ => ∑ k ∈ Finset.range (m + 1), w1 f m k * ((k : ℝ) / m) ^ (y - 1))
      atTop (𝓝 (f y)) := by
    have h := Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_laplace_lim
      f hf 1 (y - 1) one_pos (by linarith : (0 : ℝ) < y - 1)
    have hfy : (1 : ℝ) + (y - 1) = y := by ring
    rw [hfy] at h
    exact h
  have hI : ∀ m : ℕ, ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (y - 1) ∂(pwMuX f 1 m)
      = ∑ k ∈ Finset.range (m + 1), w1 f m k * ((k : ℝ) / m) ^ (y - 1) := by
    intro m
    rw [pwMuX_one]
    exact eval_Ioc_rpow m (w1 f m) (fun k => w1_nonneg f hf m k) (y - 1) (by linarith)
  have hW : Tendsto (fun m : ℕ => ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (y - 1) ∂(pwMuX f 1 m)) atTop
      (𝓝 (∫ u in Set.Ioc (0 : ℝ) 1, u ^ (y - 1) ∂γ)) := by
    have hWcc := weak_gen f hf 1 one_pos γ hγ0 hγfin hmom' (fun u => u ^ (y - 1))
      (rpow_continuousOn (by linarith : (0 : ℝ) < y - 1))
    have hconvγ : ∫ u in Set.Icc (0 : ℝ) 1, u ^ (y - 1) ∂γ
        = ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (y - 1) ∂γ :=
      MeasureTheory.integral_Icc_eq_integral_Ioc' hγatom
    have hconvm : ∀ m : ℕ, ∫ u in Set.Icc (0 : ℝ) 1, u ^ (y - 1) ∂(pwMuX f 1 m)
        = ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (y - 1) ∂(pwMuX f 1 m) := by
      intro m
      rw [hI m, pwMuX_one]
      exact eval_rpow_aux m (w1 f m) (fun k => w1_nonneg f hf m k) (y - 1)
        (by linarith : (0 : ℝ) < y - 1)
    rw [← hconvγ]
    exact Filter.Tendsto.congr (fun m => hconvm m) hWcc
  exact tendsto_nhds_unique (Filter.Tendsto.congr (fun m => (hI m).symm) hS) hW

/-- Mellin identification at a general base point: for `γx` the B2
representing measure of `k ↦ f (x + k)`, `∫ u ^ θ dγx = f (x + θ)` for
`θ > 0`. The node sums converge to `f (x + θ)` by CONV-LAPCONV and to
the integral by weak convergence at base `x` (`weak_gen`). -/
theorem mellin_base (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f)
    (x : ℝ) (hx : 0 < x) (γx : Measure ℝ)
    (hγx0 : γx (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hγxfin : IsFiniteMeasure γx)
    (hmomx : ∀ k : ℕ, f (x + (k : ℝ)) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γx)
    (θ : ℝ) (hθ : 0 < θ) :
    ∫ u in Set.Icc (0 : ℝ) 1, u ^ θ ∂γx = f (x + θ) := by
  haveI := hγxfin
  have hT : Tendsto (fun m : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, u ^ θ ∂(pwMuX f x m)) atTop
      (𝓝 (f (x + θ))) := by
    have h := Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_laplace_lim
      f hf x θ hx hθ
    have hev : ∀ m : ℕ, ∫ u in Set.Icc (0 : ℝ) 1, u ^ θ ∂(pwMuX f x m)
        = ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
            (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
              f (x + (k : ℝ) + (i : ℝ)))) * ((k : ℝ) / m) ^ θ :=
      fun m => eval_rpow f hf x hx θ hθ m
    exact Filter.Tendsto.congr (fun m => (hev m).symm) h
  have hW : Tendsto (fun m : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, u ^ θ ∂(pwMuX f x m)) atTop
      (𝓝 (∫ u in Set.Icc (0 : ℝ) 1, u ^ θ ∂γx)) :=
    weak_gen f hf x hx γx hγx0 hγxfin hmomx (fun u => u ^ θ) (rpow_continuousOn hθ)
  exact tendsto_nhds_unique hW hT

/-- Tangent-line (concavity) bound for `t ↦ t ^ (1 - z)`, `0 < z < 1`,
from Bernoulli's inequality for real exponents. -/
theorem rpow_tangent (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    ∀ s t : ℝ, 0 < s → 0 < t →
      t ^ (1 - z) ≤ s ^ (1 - z) + (1 - z) * s ^ (-z) * (t - s) := by
  have h1z : (0 : ℝ) < 1 - z := by linarith
  have hkey : ∀ w : ℝ, 0 < w → w ^ (1 - z) ≤ 1 + (1 - z) * (w - 1) := by
    intro w hw
    set v := w ^ (1 - z) with hv
    have hvpos : 0 < v := Real.rpow_pos_of_pos hw _
    have hr : (1 : ℝ) < 1 / (1 - z) := one_lt_one_div h1z (by linarith)
    have hbern := one_add_mul_self_le_rpow_one_add
      (show (-1 : ℝ) ≤ v - 1 by linarith) (le_of_lt hr)
    rw [show (1 : ℝ) + (v - 1) = v by ring] at hbern
    have hvw : v ^ (1 / (1 - z)) = w := by
      rw [hv, ← Real.rpow_mul (le_of_lt hw),
        show (1 - z) * (1 / (1 - z)) = 1 by field_simp, Real.rpow_one]
    rw [hvw] at hbern
    have h3 : (v - 1) / (1 - z) ≤ w - 1 := by
      have he : (1 / (1 - z)) * (v - 1) = (v - 1) / (1 - z) := by
        ring
      rw [he] at hbern
      linarith
    have h4 : v - 1 ≤ (w - 1) * (1 - z) := (div_le_iff₀ h1z).1 h3
    rw [mul_comm] at h4
    linarith
  intro s t hs ht
  have hw : (0 : ℝ) < t / s := div_pos ht hs
  have h := hkey (t / s) hw
  have hspos : (0 : ℝ) < s ^ (1 - z) := Real.rpow_pos_of_pos hs _
  have h2 : (t / s) ^ (1 - z) * s ^ (1 - z)
      ≤ (1 + (1 - z) * (t / s - 1)) * s ^ (1 - z) :=
    mul_le_mul_of_nonneg_right h (le_of_lt hspos)
  have hscale : (t / s) ^ (1 - z) * s ^ (1 - z) = t ^ (1 - z) := by
    rw [Real.div_rpow (le_of_lt ht) (le_of_lt hs),
      div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hs _))]
  rw [hscale] at h2
  have hRHS : (1 + (1 - z) * (t / s - 1)) * s ^ (1 - z)
      = s ^ (1 - z) + (1 - z) * s ^ (-z) * (t - s) := by
    have e1 : s ^ (1 - z : ℝ) = s * s ^ (-z) := by
      rw [show (1 - z : ℝ) = 1 + (-z) by ring, Real.rpow_add hs, Real.rpow_one]
    rw [e1]
    field_simp
  rwa [hRHS] at h2

/-- The absorption identity: `∑ₖ C(m,k) u^k (1-u)^{m-k} · m/(k+1)
= m / ((m+1) u) · (1 - (1-u)^{m+1}) ≤ 1 / u` for `u ∈ (0, 1]`, `m ≥ 1`. -/
theorem absorption (m : ℕ) (hm : 1 ≤ m) (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k) *
        ((m : ℝ) / (k + 1))
      ≤ 1 / u := by
  have hmu : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hterm : ∀ k : ℕ, k ≤ m → (m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k) *
        ((m : ℝ) / (k + 1))
      = (((m : ℝ) / ((m : ℝ) + 1)) / u) * (((m + 1).choose (k + 1) : ℝ) * u ^ (k + 1) *
        (1 - u) ^ (m - k)) := by
    intro k hk
    have hck : ((m + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1)
        = ((m : ℝ) + 1) * (m.choose k : ℝ) := by
      have h := Nat.add_one_mul_choose_eq m k
      calc ((m + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1)
          = (((m + 1).choose (k + 1) * (k + 1) : ℕ) : ℝ) := by
            simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        _ = (((m + 1) * (m.choose k) : ℕ) : ℝ) := by rw [h]
        _ = ((m : ℝ) + 1) * (m.choose k : ℝ) := by
            simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hupos : u ≠ 0 := ne_of_gt hu0
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hC : (m.choose k : ℝ)
        = ((m + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) / ((m : ℝ) + 1) := by
      rw [eq_div_iff hm1, mul_comm]
      exact hck.symm
    have hpow : u ^ (k + 1) = u ^ k * u := by rw [pow_succ]
    rw [hC]
    field_simp
    rw [hpow]
    ring
  have hsum : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k) *
        ((m : ℝ) / (k + 1))
      = ((m : ℝ) / ((m : ℝ) + 1)) * ((1 - (1 - u) ^ (m + 1)) / u) := by
    rw [Finset.sum_congr rfl (fun k hk => hterm k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))]
    rw [← Finset.mul_sum]
    have hshift : ∑ k ∈ Finset.range (m + 1), ((m + 1).choose (k + 1) : ℝ) * u ^ (k + 1) *
          (1 - u) ^ (m - k)
        = 1 - (1 - u) ^ (m + 1) := by
      have hfull := add_pow u (1 - u) (m + 1)
      rw [show u + (1 - u) = (1 : ℝ) by ring, one_pow] at hfull
      have hsplit : (∑ j ∈ Finset.range (m + 1 + 1), u ^ j * (1 - u) ^ (m + 1 - j) *
            ((m + 1).choose j : ℝ))
          = (1 - u) ^ (m + 1) + ∑ k ∈ Finset.range (m + 1), ((m + 1).choose (k + 1) : ℝ) *
            u ^ (k + 1) * (1 - u) ^ (m - k) := by
        have hcong : (∑ j ∈ Finset.range (m + 1 + 1), u ^ j * (1 - u) ^ (m + 1 - j) *
              ((m + 1).choose j : ℝ))
            = ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) * u ^ j *
              (1 - u) ^ (m + 1 - j) :=
          Finset.sum_congr rfl (fun j _ => by ring)
        have e : ∀ k ∈ Finset.range (m + 1), ((m + 1).choose (k + 1) : ℝ) * u ^ (k + 1) *
              (1 - u) ^ (m + 1 - (k + 1))
            = ((m + 1).choose (k + 1) : ℝ) * u ^ (k + 1) * (1 - u) ^ (m - k) := by
          intro k _
          rw [show m + 1 - (k + 1) = m - k from by omega]
        rw [hcong, Finset.sum_range_succ', Finset.sum_congr rfl e,
          add_comm (∑ k ∈ Finset.range (m + 1), ((m + 1).choose (k + 1) : ℝ) * u ^ (k + 1) *
            (1 - u) ^ (m - k)), add_right_cancel_iff]
        simp
      rw [hsplit] at hfull
      linarith
    rw [hshift, div_mul_eq_mul_div, mul_div_assoc]
  rw [hsum]
  have hnn : (0 : ℝ) ≤ 1 - (1 - u) ^ (m + 1) := by
    have h1 : (1 - u) ^ (m + 1) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    linarith
  have hfrac : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    linarith
  calc ((m : ℝ) / ((m : ℝ) + 1)) * ((1 - (1 - u) ^ (m + 1)) / u)
      ≤ 1 * ((1 - (1 - u) ^ (m + 1)) / u) := by
        apply mul_le_mul_of_nonneg_right hfrac
        exact div_nonneg hnn (le_of_lt hu0)
    _ ≤ 1 * (1 / u) := by
        apply mul_le_mul_of_nonneg_left _ zero_le_one
        exact (div_le_div_iff_of_pos_right hu0).2 (by have hnn2 : (0:ℝ) ≤ (1 - u) ^ (m + 1) := pow_nonneg (by linarith : (0:ℝ) ≤ 1 - u) _; linarith : 1 - (1 - u) ^ (m + 1) ≤ 1)
    _ = 1 / u := one_mul _

/-- Weighted tangent bound: for positive weights with positive total mass,
`∑ pᵢ cᵢ ^ (1 - z) ≤ P · (S / P) ^ (1 - z)` where `S = ∑ pᵢ cᵢ`
(Jensen for the concave power, via `rpow_tangent` at the mean). -/
theorem weighted_tangent (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) {ι : Type*} (s : Finset ι)
    (p c : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hc : ∀ i ∈ s, 0 < c i)
    (hP : 0 < ∑ i ∈ s, p i) :
    ∑ i ∈ s, p i * c i ^ (1 - z)
      ≤ (∑ i ∈ s, p i) * ((∑ i ∈ s, p i * c i) / (∑ i ∈ s, p i)) ^ (1 - z) := by
  set P := ∑ i ∈ s, p i with hPdef
  set S := ∑ i ∈ s, p i * c i with hSdef
  set m := S / P with hmdef
  have hterm : ∀ i ∈ s, 0 ≤ p i * c i := fun i hi => mul_nonneg (hp i hi) (le_of_lt (hc i hi))
  have hS : 0 < S := by
    by_contra hcon
    push_neg at hcon
    have hSeq : S = 0 := le_antisymm hcon (Finset.sum_nonneg hterm)
    have hall : ∀ i ∈ s, p i * c i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hSeq
    have hpz : ∀ i ∈ s, p i = 0 := by
      intro i hi
      rcases mul_eq_zero.1 (hall i hi) with h | h
      · exact h
      · linarith [hc i hi]
    rw [hPdef, Finset.sum_eq_zero hpz] at hP
    exact lt_irrefl 0 hP
  have hmpos : 0 < m := div_pos hS hP
  have hmP : m * P = S := div_mul_cancel₀ S (ne_of_gt hP)
  have key : ∀ i ∈ s, p i * c i ^ (1 - z)
      ≤ p i * (m ^ (1 - z) + (1 - z) * m ^ (-z) * (c i - m)) :=
    fun i hi => mul_le_mul_of_nonneg_left (rpow_tangent z hz0 hz1 m (c i) hmpos (hc i hi))
      (hp i hi)
  have hB : ∑ i ∈ s, p i * ((1 - z) * m ^ (-z) * (c i - m)) = 0 := by
    have hform : ∑ i ∈ s, p i * ((1 - z) * m ^ (-z) * (c i - m))
        = (1 - z) * m ^ (-z) * (S - m * P) := by
      have e1 : ∀ i ∈ s, p i * ((1 - z) * m ^ (-z) * (c i - m))
          = (1 - z) * m ^ (-z) * (p i * c i - p i * m) := fun i _ => by ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← hSdef, ← Finset.sum_mul, ← hPdef]
      ring
    rw [hform, hmP, sub_self, mul_zero]
  calc ∑ i ∈ s, p i * c i ^ (1 - z)
      ≤ ∑ i ∈ s, p i * (m ^ (1 - z) + (1 - z) * m ^ (-z) * (c i - m)) :=
        Finset.sum_le_sum key
    _ = ∑ i ∈ s, (p i * m ^ (1 - z) + p i * ((1 - z) * m ^ (-z) * (c i - m))) :=
        Finset.sum_congr rfl (fun i _ => by ring)
    _ = (∑ i ∈ s, p i * m ^ (1 - z)) + ∑ i ∈ s, p i * ((1 - z) * m ^ (-z) * (c i - m)) :=
        Finset.sum_add_distrib
    _ = P * m ^ (1 - z) := by rw [← Finset.sum_mul, ← hPdef, hB, add_zero]

/-- The Bernstein dominator: for `0 < z < 1`, `m ≥ 1`, `u ∈ (0, 1]`,
`B_m(u ^ (z - 1))(u) ≤ 2 ^ (1 - z) * u ^ (z - 1)`, where `B_m` is the
Bernstein operator. The `k = 0` term vanishes; for `k ≥ 1` the node is
shifted up (`(k/m) ^ (z-1) ≤ 2 ^ (1-z) ((k+1)/m) ^ (z-1)`), and Jensen
(`weighted_tangent`) at the shifted nodes closes via `absorption`. -/
theorem bernstein_dominator (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (m : ℕ) (hm : 1 ≤ m)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k) *
        ((k : ℝ) / m) ^ (z - 1)
      ≤ 2 ^ (1 - z) * u ^ (z - 1) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have h1u : (0 : ℝ) ≤ 1 - u := by linarith
  set p' : ℕ → ℝ := fun j => (m.choose (j + 1) : ℝ) * u ^ (j + 1) * (1 - u) ^ (m - (j + 1))
    with hp'def
  set P' : ℝ := ∑ j ∈ Finset.range m, p' j with hP'def
  have hp'nn : ∀ j, 0 ≤ p' j := fun j =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hu0) _))
      (pow_nonneg h1u _)
  have hfull : (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k))
      = 1 := by
    have h := add_pow u (1 - u) m
    rw [show u + (1 - u) = (1 : ℝ) by ring, one_pow] at h
    have hcong : (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k))
        = ∑ k ∈ Finset.range (m + 1), u ^ k * (1 - u) ^ (m - k) * (m.choose k : ℝ) :=
      Finset.sum_congr rfl (fun k _ => by ring)
    rw [hcong]
    exact h.symm
  have hsplit := Finset.sum_range_succ'
    (fun k => (m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k)) m
  have hF0 : (m.choose 0 : ℝ) * u ^ 0 * (1 - u) ^ (m - 0) = (1 - u) ^ m := by simp
  have hP'le : P' ≤ 1 := by
    rw [hfull] at hsplit
    rw [hF0] at hsplit
    have hnn : (0 : ℝ) ≤ (1 - u) ^ m := pow_nonneg h1u m
    linarith
  have hP'nn : 0 ≤ P' := Finset.sum_nonneg (fun j _ => hp'nn j)
  -- step A: the node shift, termwise
  have hnode : ∀ j : ℕ, (((j : ℝ) + 1) / m) ^ (z - 1)
      ≤ 2 ^ (1 - z) * (((j : ℝ) + 2) / m) ^ (z - 1) := by
    intro j
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hbase : (0 : ℝ) < ((j : ℝ) + 1) / ((j : ℝ) + 2) := div_pos hj1 hj2
    have hge : (1 : ℝ) / 2 ≤ ((j : ℝ) + 1) / ((j : ℝ) + 2) := by
      rw [le_div_iff₀ hj2]
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      nlinarith
    have hratio : (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ (z - 1) ≤ (1 / 2 : ℝ) ^ (z - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hge (by linarith)
    have hhalf : (1 / 2 : ℝ) ^ (z - 1) = 2 ^ (1 - z) := by
      have e : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      rw [e, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    have hfac : (((j : ℝ) + 1) / m) = (((j : ℝ) + 1) / ((j : ℝ) + 2)) * (((j : ℝ) + 2) / m) := by
      field_simp
    rw [hfac, Real.mul_rpow (le_of_lt hbase) (div_nonneg (le_of_lt hj2) (le_of_lt hmR))]
    exact mul_le_mul_of_nonneg_right (by rwa [← hhalf]) (Real.rpow_nonneg
      (div_nonneg (le_of_lt hj2) (le_of_lt hmR)) _)
  -- split off the vanishing k = 0 term
  have hBsplit : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k) *
        ((k : ℝ) / m) ^ (z - 1)
      = ∑ j ∈ Finset.range m, p' j * (((j : ℝ) + 1) / m) ^ (z - 1) := by
    rw [Finset.sum_range_succ']
    have h0 : (m.choose 0 : ℝ) * u ^ 0 * (1 - u) ^ (m - 0) * (((0 : ℕ) : ℝ) / m) ^ (z - 1)
        = 0 := by
      rw [Nat.cast_zero, zero_div, Real.zero_rpow (by linarith : z - 1 ≠ 0), mul_zero]
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    have hcast : (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast]
  rw [hBsplit]
  have hstepA : ∑ j ∈ Finset.range m, p' j * (((j : ℝ) + 1) / m) ^ (z - 1)
      ≤ 2 ^ (1 - z) * ∑ j ∈ Finset.range m, p' j * (((j : ℝ) + 2) / m) ^ (z - 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    calc p' j * (((j : ℝ) + 1) / m) ^ (z - 1)
        ≤ p' j * (2 ^ (1 - z) * (((j : ℝ) + 2) / m) ^ (z - 1)) :=
          mul_le_mul_of_nonneg_left (hnode j) (hp'nn j)
      _ = 2 ^ (1 - z) * (p' j * (((j : ℝ) + 2) / m) ^ (z - 1)) := by ring
  refine hstepA.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _))
  -- the shifted-node sum is at most u ^ (z - 1)
  have hcform : ∀ j : ℕ, ((m : ℝ) / ((j : ℝ) + 2)) ^ (1 - z) = (((j : ℝ) + 2) / m) ^ (z - 1) := by
    intro j
    have hx : (0 : ℝ) ≤ ((j : ℝ) + 2) / m := div_nonneg (by positivity) (le_of_lt hmR)
    rw [← inv_div, Real.inv_rpow hx, ← Real.rpow_neg hx]
    congr 1
    ring
  have hsum_eq : ∑ j ∈ Finset.range m, p' j * (((j : ℝ) + 2) / m) ^ (z - 1)
      = ∑ j ∈ Finset.range m, p' j * ((m : ℝ) / ((j : ℝ) + 2)) ^ (1 - z) :=
    Finset.sum_congr rfl (fun j _ => by rw [← hcform j])
  rw [hsum_eq]
  by_cases hP'0 : P' = 0
  · have hall : ∀ j ∈ Finset.range m, p' j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp'nn j)).1 hP'0
    rw [Finset.sum_eq_zero (fun j hj => by rw [hall j hj, zero_mul])]
    exact le_of_lt (Real.rpow_pos_of_pos hu0 _)
  · have hP'pos : 0 < P' := lt_of_le_of_ne hP'nn (Ne.symm hP'0)
    -- first moment of the shifted weights, via absorption
    have hS'nn : 0 ≤ ∑ j ∈ Finset.range m, p' j * ((m : ℝ) / ((j : ℝ) + 2)) :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hp'nn j)
        (le_of_lt (div_pos hmR (by positivity))))
    have hS' : ∑ j ∈ Finset.range m, p' j * ((m : ℝ) / ((j : ℝ) + 2)) ≤ 1 / u := by
      have hden : ∀ j : ℕ, ((j : ℝ) + 2) = (((j + 1 : ℕ) : ℝ) + 1) := by
        intro j
        push_cast
        ring
      have hS'eq : ∑ j ∈ Finset.range m, p' j * ((m : ℝ) / ((j : ℝ) + 2))
          = ∑ j ∈ Finset.range m, (m.choose (j + 1) : ℝ) * u ^ (j + 1) * (1 - u) ^ (m - (j + 1)) *
              ((m : ℝ) / (((j + 1 : ℕ) : ℝ) + 1)) :=
        Finset.sum_congr rfl (fun j _ => by rw [hden j])
      have hsplitA := Finset.sum_range_succ'
        (fun k => (m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k) * ((m : ℝ) / ((k : ℝ) + 1))) m
      have hA0 : (m.choose 0 : ℝ) * u ^ 0 * (1 - u) ^ (m - 0) * ((m : ℝ) / (((0 : ℕ) : ℝ) + 1))
          = (m : ℝ) * (1 - u) ^ m := by
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero,
          Nat.cast_zero, zero_add, div_one]
        ring
      have hA0nn : (0 : ℝ) ≤ (m : ℝ) * (1 - u) ^ m :=
        mul_nonneg (le_of_lt hmR) (pow_nonneg h1u m)
      have habs := absorption m hm u hu0 hu1
      rw [hsplitA, hA0] at habs
      rw [hS'eq]
      linarith [hA0nn]
    have htan := weighted_tangent z hz0 hz1 (Finset.range m) p' (fun j => (m : ℝ) / ((j : ℝ) + 2))
      (fun j _ => hp'nn j) (fun j _ => div_pos hmR (by positivity)) (by rw [hP'def] at hP'pos; exact hP'pos)
    -- htan's mass terms are the unfolded sums; fold them back to P' / S'
    rw [← hP'def] at htan
    refine htan.trans ?_
    have hmono : ((∑ j ∈ Finset.range m, p' j * ((m : ℝ) / ((j : ℝ) + 2))) / P') ^ (1 - z)
        ≤ ((1 / u) / P') ^ (1 - z) :=
      Real.rpow_le_rpow (div_nonneg hS'nn (le_of_lt hP'pos)) ((div_le_div_iff_of_pos_right hP'pos).2 hS')
        (by linarith)
    have heq : ((1 / u) / P') ^ (1 - z) = u ^ (z - 1) / P' ^ (1 - z) := by
      rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ 1 / u) hP'nn]
      congr 1
      have e : (1 / u : ℝ) = u⁻¹ := by rw [one_div]
      rw [e, Real.inv_rpow (le_of_lt hu0), ← Real.rpow_neg (le_of_lt hu0)]
      congr 1
      ring
    have hfactor : P' * (u ^ (z - 1) / P' ^ (1 - z)) = u ^ (z - 1) * P' ^ z := by
      have e : (P' : ℝ) ^ z = P' / P' ^ (1 - z) := by
        have h2 : (P' : ℝ) ^ (1 - (1 - z)) = P' / P' ^ (1 - z) := by
          rw [Real.rpow_sub hP'pos, Real.rpow_one]
        have h3 : (1 : ℝ) - (1 - z) = z := by ring
        rw [h3] at h2
        exact h2
      rw [e]
      field_simp
    have hP'z : (P' : ℝ) ^ z ≤ 1 := Real.rpow_le_one hP'nn hP'le hz0.le
    calc P' * ((∑ j ∈ Finset.range m, p' j * ((m : ℝ) / ((j : ℝ) + 2))) / P') ^ (1 - z)
        ≤ P' * ((1 / u) / P') ^ (1 - z) := mul_le_mul_of_nonneg_left hmono hP'nn
      _ = P' * (u ^ (z - 1) / P' ^ (1 - z)) := by rw [heq]
      _ = u ^ (z - 1) * P' ^ z := hfactor
      _ ≤ u ^ (z - 1) * 1 := mul_le_mul_of_nonneg_left hP'z (Real.rpow_nonneg (le_of_lt hu0) _)
      _ = u ^ (z - 1) := mul_one _

/-- The Bernstein identity against the moment measure: for any `g`,
`∫ B_m g dγ = ∑ₖ w1 f m k * g (k / m)`. No regularity on `g` is needed —
the identity is a finite manipulation of the moment relations. -/
theorem bernstein_id (f : ℝ → ℝ) (γ : Measure ℝ)
    (hγfin : IsFiniteMeasure γ)
    (hmom : ∀ k : ℕ, f ((k : ℝ) + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ)
    (m : ℕ) (g : ℝ → ℝ) :
    ∫ u in Set.Icc (0 : ℝ) 1, (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * u ^ k *
        (1 - u) ^ (m - k) * g ((k : ℝ) / m)) ∂γ
      = ∑ k ∈ Finset.range (m + 1), w1 f m k * g ((k : ℝ) / m) := by
  haveI := hγfin
  have hInt : ∀ k : ℕ, IntegrableOn (fun u : ℝ => (m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k) *
      g ((k : ℝ) / m)) (Set.Icc (0 : ℝ) 1) γ := by
    intro k
    apply intOn_of_continuous_bounded _
      ((|(m.choose k : ℝ)| + 1) * (|g ((k : ℝ) / m)| + 1)) (by positivity)
    · intro u hu
      have hu1 : |u| ≤ 1 := by
        rw [abs_of_nonneg hu.1]
        exact hu.2
      have h1u1 : |1 - u| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
        linarith [hu.1]
      rw [Real.norm_eq_abs]
      have e : |(m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k) * g ((k : ℝ) / m)|
          = |(m.choose k : ℝ)| * (|u| ^ k * |1 - u| ^ (m - k)) * |g ((k : ℝ) / m)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
        ring
      rw [e]
      have hmid : |u| ^ k * |1 - u| ^ (m - k) ≤ 1 :=
        mul_le_one₀ (pow_le_one₀ (abs_nonneg u) hu1) (pow_nonneg (abs_nonneg _) _)
          (pow_le_one₀ (abs_nonneg _) h1u1)
      calc |(m.choose k : ℝ)| * (|u| ^ k * |1 - u| ^ (m - k)) * |g ((k : ℝ) / m)|
          ≤ |(m.choose k : ℝ)| * 1 * |g ((k : ℝ) / m)| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left hmid (abs_nonneg _)
        _ ≤ (|(m.choose k : ℝ)| + 1) * (|g ((k : ℝ) / m)| + 1) := by
            rw [mul_one]
            exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
              (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
              (by positivity : (0 : ℝ) ≤ |(m.choose k : ℝ)| + 1)
    · fun_prop
  rw [MeasureTheory.integral_finsetSum _ (fun k _ => hInt k)]
  apply Finset.sum_congr rfl
  intro k _
  have hterm : ∫ u in Set.Icc (0 : ℝ) 1, (m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k) *
        g ((k : ℝ) / m) ∂γ
      = ((m.choose k : ℝ) * g ((k : ℝ) / m)) *
        ∫ u in Set.Icc (0 : ℝ) 1, u ^ k * (1 - u) ^ (m - k) ∂γ := by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
    intro u _
    ring
  rw [hterm]
  have hexp : ∀ u : ℝ, u ^ k * (1 - u) ^ (m - k)
      = ∑ i ∈ Finset.range (m - k + 1), ((m - k).choose i : ℝ) * (-1) ^ i * u ^ (k + i) := by
    intro u
    have h := add_pow (-u) (1 : ℝ) (m - k)
    rw [show (-u) + 1 = 1 - u by ring] at h
    have h2 : u ^ k * (1 - u) ^ (m - k) = u ^ k * ∑ i ∈ Finset.range (m - k + 1),
        ((m - k).choose i : ℝ) * (-1) ^ i * u ^ i := by
      rw [h, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hneg : (-u) ^ i = (-1) ^ i * u ^ i := by
        rw [← mul_pow, neg_one_mul]
      rw [hneg, one_pow, mul_one]
      ring
    rw [h2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have e : u ^ k * (((m - k).choose i : ℝ) * (-1) ^ i * u ^ i)
        = ((m - k).choose i : ℝ) * (-1) ^ i * (u ^ k * u ^ i) := by ring
    rw [e, pow_add]
  have hInt2 : ∀ i : ℕ, IntegrableOn (fun u : ℝ => ((m - k).choose i : ℝ) * (-1) ^ i *
      u ^ (k + i)) (Set.Icc (0 : ℝ) 1) γ := by
    intro i
    apply intOn_of_continuous_bounded _ (((m - k).choose i : ℝ) + 1) (by positivity)
    · intro u hu
      have hu1 : |u| ≤ 1 := by
        rw [abs_of_nonneg hu.1]
        exact hu.2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow,
        mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
      calc ((m - k).choose i : ℝ) * |u| ^ (k + i) ≤ ((m - k).choose i : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg u) hu1) (Nat.cast_nonneg _)
        _ ≤ ((m - k).choose i : ℝ) + 1 := by rw [mul_one]; exact le_add_of_nonneg_right zero_le_one
    · fun_prop
  have hsum2 : ∫ u in Set.Icc (0 : ℝ) 1, u ^ k * (1 - u) ^ (m - k) ∂γ
      = ∑ i ∈ Finset.range (m - k + 1), ((m - k).choose i : ℝ) * (-1) ^ i *
        f (1 + (k : ℝ) + (i : ℝ)) := by
    have hEq : (fun u => u ^ k * (1 - u) ^ (m - k)) =ᵐ[γ.restrict (Set.Icc (0 : ℝ) 1)]
        (fun u => ∑ i ∈ Finset.range (m - k + 1), ((m - k).choose i : ℝ) * (-1) ^ i *
          u ^ (k + i)) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu using hexp u
    rw [MeasureTheory.integral_congr_ae hEq, MeasureTheory.integral_finsetSum _
      (fun i _ => hInt2 i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [MeasureTheory.integral_const_mul]
    have hmi := hmom (k + i)
    rw [Nat.cast_add] at hmi
    rw [← hmi, show (k : ℝ) + (i : ℝ) + 1 = 1 + (k : ℝ) + (i : ℝ) by ring]
  rw [hsum2]
  simp only [w1]
  ring

/-- The uniform bound `S_m(z) ≤ 2 ^ (1 - z) * f z` for the base-`1`
node sums at an auxiliary exponent `z ∈ (0, 1)`: the Bernstein identity
against `γ`, the dominator, and the Mellin value at `z` itself
(`mellin_gt_one` at `z + 1 > 1`). -/
theorem Sm_bound (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) (γ : Measure ℝ)
    (hγ0 : γ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hγfin : IsFiniteMeasure γ)
    (hmom : ∀ k : ℕ, f ((k : ℝ) + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ)
    (hγatom : γ {0} = 0) (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (hGzle : ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (z - 1) ∂γ ≤ f z)
    (hIz : IntegrableOn (fun u : ℝ => u ^ (z - 1)) (Set.Ioc (0 : ℝ) 1) γ) :
    ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.range (m + 1), w1 f m k * ((k : ℝ) / m) ^ (z - 1)
      ≤ 2 ^ (1 - z) * f z := by
  haveI := hγfin
  intro m hm
  have hId := bernstein_id f γ hγfin hmom m (fun u => u ^ (z - 1))
  have hmono : ∫ u in Set.Icc (0 : ℝ) 1, (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * u ^ k *
        (1 - u) ^ (m - k) * ((k : ℝ) / m) ^ (z - 1)) ∂γ
      ≤ ∫ u in Set.Icc (0 : ℝ) 1, 2 ^ (1 - z) * u ^ (z - 1) ∂γ := by
    have hsumInt : IntegrableOn (fun u : ℝ => ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * u ^ k *
        (1 - u) ^ (m - k) * ((k : ℝ) / m) ^ (z - 1)) (Set.Icc (0 : ℝ) 1) γ := by
      have hfun2 : (fun u : ℝ => ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * u ^ k *
          (1 - u) ^ (m - k) * ((k : ℝ) / m) ^ (z - 1))
          = ∑ k ∈ Finset.range (m + 1), (fun u : ℝ => (m.choose k : ℝ) * u ^ k *
            (1 - u) ^ (m - k) * ((k : ℝ) / m) ^ (z - 1)) := by
        exact (Finset.sum_fn _ _).symm
      rw [hfun2]
      have hpiece : ∀ k : ℕ, IntegrableOn (fun u : ℝ => (m.choose k : ℝ) * u ^ k *
          (1 - u) ^ (m - k) * ((k : ℝ) / m) ^ (z - 1)) (Set.Icc (0 : ℝ) 1) γ := by
        intro k
        apply intOn_of_continuous_bounded _ (|(m.choose k : ℝ) * ((k : ℝ) / m) ^ (z - 1)| + 1)
          (by positivity)
        · intro u hu
          have hu1 : |u| ≤ 1 := by
            rw [abs_of_nonneg hu.1]
            exact hu.2
          have h1u1 : |1 - u| ≤ 1 := by
            rw [abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
            linarith [hu.1]
          have hmid : |u| ^ k * |1 - u| ^ (m - k) ≤ 1 :=
            mul_le_one₀ (pow_le_one₀ (abs_nonneg u) hu1) (pow_nonneg (abs_nonneg _) _)
              (pow_le_one₀ (abs_nonneg _) h1u1)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
          calc |(m.choose k : ℝ)| * |u| ^ k * |1 - u| ^ (m - k) * |((k : ℝ) / m) ^ (z - 1)|
              = (|(m.choose k : ℝ)| * |((k : ℝ) / m) ^ (z - 1)|) * (|u| ^ k * |1 - u| ^ (m - k)) := by
                ring
            _ ≤ (|(m.choose k : ℝ)| * |((k : ℝ) / m) ^ (z - 1)|) * 1 :=
                mul_le_mul_of_nonneg_left hmid (by positivity)
            _ = |(m.choose k : ℝ) * ((k : ℝ) / m) ^ (z - 1)| := by rw [mul_one, abs_mul]
            _ ≤ |(m.choose k : ℝ) * ((k : ℝ) / m) ^ (z - 1)| + 1 :=
                le_add_of_nonneg_right zero_le_one
        · fun_prop
      exact integrable_finsetSum' _ (fun k _ => hpiece k)
    have hdomInt : IntegrableOn (fun u : ℝ => 2 ^ (1 - z) * u ^ (z - 1)) (Set.Icc (0 : ℝ) 1) γ := by
      have hIcc : IntegrableOn (fun u : ℝ => u ^ (z - 1)) (Set.Icc (0 : ℝ) 1) γ := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc' (measure_ne_top γ {0})]
        exact hIz
      exact hIcc.const_mul _
    have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) 1, (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * u ^ k *
        (1 - u) ^ (m - k) * ((k : ℝ) / m) ^ (z - 1)) ≤ 2 ^ (1 - z) * u ^ (z - 1) := by
      intro u hu
      by_cases hu0 : u = 0
      · subst hu0
        have hz1' : z - 1 ≠ 0 := by linarith
        have hsum0 : (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (0 : ℝ) ^ k *
            (1 - 0) ^ (m - k) * ((k : ℝ) / m) ^ (z - 1)) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          by_cases hk0 : k = 0
          · subst hk0
            simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, sub_zero, one_pow,
              Nat.cast_zero, zero_div, Real.zero_rpow hz1', mul_zero, one_mul]
          · rw [zero_pow hk0]
            simp
        rw [Real.zero_rpow hz1', mul_zero]
        exact le_of_eq hsum0
      · exact bernstein_dominator z hz0 hz1 m hm u (lt_of_le_of_ne hu.1 (Ne.symm hu0)) hu.2
    exact MeasureTheory.setIntegral_mono_on hsumInt hdomInt measurableSet_Icc hpoint
  have hRHS : ∫ u in Set.Icc (0 : ℝ) 1, 2 ^ (1 - z) * u ^ (z - 1) ∂γ
      ≤ 2 ^ (1 - z) * f z := by
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc' hγatom]
    exact mul_le_mul_of_nonneg_left hGzle (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)
  rw [hId] at hmono
  exact hmono.trans hRHS

/-- Auxiliary: peeling one term off a finite sum. -/
theorem sum_eq_add_sum_diff_singleton' {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s : Finset α) (g : α → β) {a : α} (ha : a ∈ s) :
    ∑ i ∈ s, g i = g a + ∑ i ∈ s \ {a}, g i := by
  rw [Finset.sdiff_singleton_eq_erase]
  exact (Finset.add_sum_erase s g ha).symm

/-- The forward difference `Δ^j f (a) = ∑ᵢ (-1)ⁱ C(j,i) f (a + i)`
(step `1`). -/
def Dd (f : ℝ → ℝ) (j : ℕ) (a : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * f (a + (i : ℝ))

/-- The difference recurrence `Δ^{j+1} f (a) = Δ^j f (a) - Δ^j f (a + 1)`
(pure binomial algebra). -/
theorem Dd_succ (f : ℝ → ℝ) (j : ℕ) (a : ℝ) :
    Dd f (j + 1) a = Dd f j a - Dd f j (a + 1) := by
  have hB : ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose (i + 1) : ℝ) *
        f (a + ((i : ℝ) + 1))
      = f a - Dd f j a := by
    have h1 : ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose (i + 1) : ℝ) *
          f (a + ((i : ℝ) + 1))
        = ∑ l ∈ Finset.range (j + 2), (-1 : ℝ) ^ (l - 1) * (j.choose l : ℝ) * f (a + (l : ℝ))
          - (j.choose 0 : ℝ) * f a := by
      have hshift := Finset.sum_range_succ'
        (fun l : ℕ => (-1 : ℝ) ^ (l - 1) * (j.choose l : ℝ) * f (a + (l : ℝ))) (j + 1)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
        at hshift
      have hG0 : (-1 : ℝ) ^ (0 - 1) * (j.choose 0 : ℝ) * f a
          = (j.choose 0 : ℝ) * f a := by simp
      rw [hG0] at hshift
      linarith [hshift]
    rw [h1]
    have h2 : ∑ l ∈ Finset.range (j + 2), (-1 : ℝ) ^ (l - 1) * (j.choose l : ℝ) * f (a + (l : ℝ))
        = ∑ l ∈ Finset.range (j + 1), (-1 : ℝ) ^ (l - 1) * (j.choose l : ℝ) * f (a + (l : ℝ)) := by
      rw [Finset.sum_range_succ]
      have hzero : (j.choose (j + 1) : ℝ) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]
        simp
      rw [hzero, mul_zero, zero_mul, add_zero]
    rw [h2]
    have h3 : ∀ l : ℕ, 1 ≤ l → (-1 : ℝ) ^ (l - 1) * (j.choose l : ℝ) * f (a + (l : ℝ))
        = -((-1 : ℝ) ^ l * (j.choose l : ℝ) * f (a + (l : ℝ))) := by
      intro l hl
      obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      rw [Nat.succ_sub_one, pow_succ]
      ring
    have h4 : ∑ l ∈ Finset.range (j + 1), (-1 : ℝ) ^ (l - 1) * (j.choose l : ℝ) * f (a + (l : ℝ))
        = -Dd f j a + 2 * ((j.choose 0 : ℝ) * f a) := by
      rw [sum_eq_add_sum_diff_singleton' (Finset.range (j + 1)) _ (a := 0)
        (Finset.mem_range.2 (by omega))]
      have h0term : (-1 : ℝ) ^ (0 - 1) * (j.choose 0 : ℝ) * f (a + ((0 : ℕ) : ℝ))
          = (j.choose 0 : ℝ) * f a := by
        simp
      rw [h0term]
      have h5 : ∑ l ∈ (Finset.range (j + 1)) \ {0}, (-1 : ℝ) ^ (l - 1) * (j.choose l : ℝ) *
            f (a + (l : ℝ))
          = -∑ l ∈ (Finset.range (j + 1)) \ {0}, (-1 : ℝ) ^ l * (j.choose l : ℝ) *
            f (a + (l : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro l hl
        have hl1 : 1 ≤ l := by
          have h2 : l ∈ Finset.range (j + 1) ∧ l ∉ ({0} : Finset ℕ) := by
            simpa using hl
          have hne : l ≠ 0 := by
            intro h
            apply h2.2
            rw [h]
            exact Finset.mem_singleton_self 0
          omega
        exact h3 l hl1
      rw [h5]
      have h6 : ∑ l ∈ (Finset.range (j + 1)) \ {0}, (-1 : ℝ) ^ l * (j.choose l : ℝ) *
            f (a + (l : ℝ))
          = Dd f j a - (j.choose 0 : ℝ) * f a := by
        rw [Dd, sum_eq_add_sum_diff_singleton' (Finset.range (j + 1)) _ (a := 0)
          (Finset.mem_range.2 (by omega))]
        have h0term' : (-1 : ℝ) ^ 0 * (j.choose 0 : ℝ) * f (a + ((0 : ℕ) : ℝ))
            = (j.choose 0 : ℝ) * f a := by
          simp
        rw [h0term']
        ring
      rw [h6]
      ring
    rw [h4]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    ring
  have hmain : Dd f (j + 1) a
      = f a + ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (i + 1) * ((j + 1).choose (i + 1) : ℝ) *
          f (a + ((i : ℝ) + 1)) := by
    rw [Dd, Finset.sum_range_succ']
    have h0term : (-1 : ℝ) ^ 0 * ((j + 1).choose 0 : ℝ) * f (a + ((0 : ℕ) : ℝ)) = f a := by
      simp
    rw [h0term]
    have hS : (∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ (k + 1) * ↑((j + 1).choose (k + 1)) *
          f (a + ↑(k + 1)))
        = ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (i + 1) * ↑((j + 1).choose (i + 1)) *
          f (a + (↑i + 1)) :=
      Finset.sum_congr rfl (fun i _ => by
        rw [show (((i + 1 : ℕ) : ℝ)) = (i : ℝ) + 1 from by push_cast; ring])
    rw [hS]
    ring
  have hA : ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) *
        f (a + ((i : ℝ) + 1)) = Dd f j (a + 1) := by
    rw [Dd]
    apply Finset.sum_congr rfl
    intro i _
    have harg : a + ((i : ℝ) + 1) = a + 1 + (i : ℝ) := by ring
    rw [harg]
  have hterm : ∀ i : ℕ, (-1 : ℝ) ^ (i + 1) * ((j + 1).choose (i + 1) : ℝ) *
        f (a + ((i : ℝ) + 1))
      = -((-1 : ℝ) ^ i * (j.choose i : ℝ) * f (a + ((i : ℝ) + 1)))
        - ((-1 : ℝ) ^ i * (j.choose (i + 1) : ℝ) * f (a + ((i : ℝ) + 1))) := by
    intro i
    rw [Nat.choose_succ_succ, pow_succ]
    push_cast
    ring
  rw [hmain, Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, hA, hB]
  ring

/-- Positivity of the differences (KEY-SHIFT at step `1`, via
`hausdorff_hyp_gen`). -/
theorem Dd_nonneg (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) (j : ℕ) (a : ℝ)
    (ha : 0 < a) : 0 ≤ Dd f j a := by
  have h := hausdorff_hyp_gen f hf a 1 ha one_pos j 0
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  ring_nf

/-- The telescoping identity `∑_{j < m} Δ^j f (a + 1) = f a - Δ^m f a`. -/
theorem Dd_telescope (f : ℝ → ℝ) (m : ℕ) (a : ℝ) :
    ∑ j ∈ Finset.range m, Dd f j (a + 1) = f a - Dd f m a := by
  induction m with
  | zero => simp [Dd]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Dd_succ f m a]
    ring

/-- The moment identity `∫ u ^ t (1 - u) ^ j dγ = Δ^j f (t + 1)` for
`t > 0` (binomial expansion + `mellin_gt_one` at `t + 1 + l > 1`). -/
theorem int_pow_one_sub (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) (γ : Measure ℝ)
    (hγ0 : γ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hγfin : IsFiniteMeasure γ)
    (hmom : ∀ k : ℕ, f ((k : ℝ) + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ)
    (hγatom : γ {0} = 0) (t : ℝ) (ht0 : 0 < t) (j : ℕ) :
    ∫ u in Set.Icc (0 : ℝ) 1, u ^ t * (1 - u) ^ j ∂γ = Dd f j (t + 1) := by
  haveI := hγfin
  have hexp : ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → u ^ t * (1 - u) ^ j
      = ∑ l ∈ Finset.range (j + 1), ((j.choose l : ℝ) * (-1) ^ l) * u ^ (t + (l : ℝ)) := by
    intro u hu
    have h := add_pow (-u) (1 : ℝ) j
    rw [show (-u) + 1 = 1 - u by ring] at h
    have h2 : u ^ t * (1 - u) ^ j = u ^ t * ∑ l ∈ Finset.range (j + 1),
        ((j.choose l : ℝ) * (-1) ^ l) * u ^ l := by
      rw [h, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      have hneg : (-u) ^ l = (-1) ^ l * u ^ l := by
        rw [← mul_pow, neg_one_mul]
      rw [hneg, one_pow, mul_one]
      ring
    rw [h2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have e : u ^ t * (((j.choose l : ℝ) * (-1) ^ l) * u ^ l)
        = ((j.choose l : ℝ) * (-1) ^ l) * (u ^ t * u ^ (l : ℝ)) := by
      rw [Real.rpow_natCast]
      ring
    rw [e]
    by_cases hu0 : u = 0
    · rw [hu0]
      have e1 : (0 : ℝ) ^ (t + (l : ℝ)) = 0 :=
        Real.zero_rpow (ne_of_gt (by positivity : (0 : ℝ) < t + (l : ℝ)))
      have e2 : (0 : ℝ) ^ t = 0 := Real.zero_rpow (ne_of_gt ht0)
      rw [e1, e2, zero_mul, mul_zero]
    · rw [← Real.rpow_add (lt_of_le_of_ne hu.1 (Ne.symm hu0))]
  have hInt : ∀ l : ℕ, IntegrableOn (fun u : ℝ => ((j.choose l : ℝ) * (-1) ^ l) * u ^ (t + (l : ℝ)))
      (Set.Icc (0 : ℝ) 1) γ := by
    intro l
    apply intOn_of_continuous_bounded _ ((j.choose l : ℝ) + 1) (by positivity)
    · intro u hu
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_nonneg (Nat.cast_nonneg _)]
      calc (j.choose l : ℝ) * |u ^ (t + (l : ℝ))| ≤ (j.choose l : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (by
              rw [abs_of_nonneg (Real.rpow_nonneg hu.1 _)]
              exact Real.rpow_le_one hu.1 hu.2 (by positivity)) (Nat.cast_nonneg _)
        _ ≤ (j.choose l : ℝ) + 1 := by rw [mul_one]; exact le_add_of_nonneg_right zero_le_one
    · apply ContinuousOn.mul continuousOn_const
      exact rpow_continuousOn (by positivity : (0 : ℝ) < t + (l : ℝ))
  have hEq : (fun u => u ^ t * (1 - u) ^ j) =ᵐ[γ.restrict (Set.Icc (0 : ℝ) 1)]
      (fun u => ∑ l ∈ Finset.range (j + 1), ((j.choose l : ℝ) * (-1) ^ l) * u ^ (t + (l : ℝ))) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu using hexp u hu
  rw [MeasureTheory.integral_congr_ae hEq, MeasureTheory.integral_finsetSum _
    (fun l _ => hInt l)]
  rw [Dd]
  apply Finset.sum_congr rfl
  intro l _
  rw [MeasureTheory.integral_const_mul]
  have hml := mellin_gt_one f hf γ hγ0 hγfin hmom hγatom (t + 1 + (l : ℝ)) (by have hlnn : (0:ℝ) ≤ (l:ℝ) := Nat.cast_nonneg l; linarith : (1:ℝ) < t + 1 + (l:ℝ))
  have hcc : ∫ u in Set.Icc (0 : ℝ) 1, u ^ (t + (l : ℝ)) ∂γ
      = ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (t + (l : ℝ)) ∂γ :=
    MeasureTheory.integral_Icc_eq_integral_Ioc' hγatom
  have hform : t + 1 + (l : ℝ) - 1 = t + (l : ℝ) := by ring
  rw [hform] at hml
  rw [hcc, ← hml]
  ring

/-- Continuity of the truncated Mellin kernel
`ψ_m u = u ^ t * ∑_{j < m} (1 - u) ^ j` on `Icc 0 1`. -/
theorem psi_cont (t : ℝ) (ht0 : 0 < t) (m : ℕ) : ContinuousOn
    (fun u : ℝ => u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j) (Set.Icc (0 : ℝ) 1) := by
  exact (rpow_continuousOn ht0).mul
    (continuousOn_finsetSum _ (fun j _ => by fun_prop))

/-- Integrability of the monomial pieces `u ^ t * (1 - u) ^ j` on
`Icc 0 1` against a finite `γ`. -/
theorem psi_piece_integrableOn (γ : Measure ℝ) [IsFiniteMeasure γ] (t : ℝ) (ht0 : 0 < t)
    (j : ℕ) : IntegrableOn (fun u : ℝ => u ^ t * (1 - u) ^ j) (Set.Icc (0 : ℝ) 1) γ := by
  apply intOn_of_continuous_bounded _ ((1 : ℝ) + 1) (by norm_num)
  · intro u hu
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have h1 : |u ^ t| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg hu.1 _)]
      exact Real.rpow_le_one hu.1 hu.2 (le_of_lt ht0)
    have h2 : |1 - u| ^ j ≤ 1 := by
      apply pow_le_one₀ (abs_nonneg _)
      rw [abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
      linarith [hu.1]
    calc |u ^ t| * |1 - u| ^ j ≤ 1 * 1 :=
          mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) _) zero_le_one
      _ ≤ 1 + 1 := by norm_num
  · exact (rpow_continuousOn ht0).mul (by fun_prop)

/-- The truncated-kernel moment identity:
`∫ ψ_m dγ = f t - Δ^m f t` (via `int_pow_one_sub` and the telescope). -/
theorem psi_integral (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) (γ : Measure ℝ)
    (hγ0 : γ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hγfin : IsFiniteMeasure γ)
    (hmom : ∀ k : ℕ, f ((k : ℝ) + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ)
    (hγatom : γ {0} = 0) (t : ℝ) (ht0 : 0 < t) (m : ℕ) :
    ∫ u in Set.Icc (0 : ℝ) 1, (u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j) ∂γ
      = f t - Dd f m t := by
  haveI := hγfin
  have hfun : (fun u : ℝ => u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j)
      = (fun u : ℝ => ∑ j ∈ Finset.range m, (u ^ t * (1 - u) ^ j)) := by
    funext u
    simp only [Finset.mul_sum]
  rw [hfun, MeasureTheory.integral_finsetSum _
    (fun j _ => psi_piece_integrableOn γ t ht0 j), ← Dd_telescope f m t]
  apply Finset.sum_congr rfl
  intro j _
  exact int_pow_one_sub f hf γ hγ0 hγfin hmom hγatom t ht0 j

/-- The lintegral of the truncated kernel:
`∫⁻ ofReal (ψ_m) dγ = ofReal (f t - Δ^m f t)` over `Ioc 0 1`. -/
theorem psi_value (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) (γ : Measure ℝ)
    (hγ0 : γ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hγfin : IsFiniteMeasure γ)
    (hmom : ∀ k : ℕ, f ((k : ℝ) + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ)
    (hγatom : γ {0} = 0) (t : ℝ) (ht0 : 0 < t) (m : ℕ) :
    ∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j) ∂γ
      = ENNReal.ofReal (f t - Dd f m t) := by
  haveI := hγfin
  have hIocInt : IntegrableOn (fun u : ℝ => u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j)
      (Set.Ioc (0 : ℝ) 1) γ := by
    have hIcc : IntegrableOn (fun u : ℝ => u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j)
        (Set.Icc (0 : ℝ) 1) γ := by
      have hfun : (fun u : ℝ => u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j)
          = (fun u : ℝ => ∑ j ∈ Finset.range m, (u ^ t * (1 - u) ^ j)) := by
        funext u
        simp only [Finset.mul_sum]
      rw [hfun]
      have hfun2 : (fun u : ℝ => ∑ j ∈ Finset.range m, (u ^ t * (1 - u) ^ j))
          = ∑ j ∈ Finset.range m, (fun u : ℝ => u ^ t * (1 - u) ^ j) := by
        exact (Finset.sum_fn _ _).symm
      rw [hfun2]
      exact integrable_finsetSum' _ (fun j _ => psi_piece_integrableOn γ t ht0 j)
    exact hIcc.mono_set Set.Ioc_subset_Icc_self
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[γ.restrict (Set.Ioc (0 : ℝ) 1)]
      (fun u => u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_nonneg (Real.rpow_nonneg hu.1.le _)
      (Finset.sum_nonneg (fun j _ => pow_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u) j))
  have h1 : ENNReal.ofReal (∫ u in Set.Ioc (0 : ℝ) 1,
        (u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j) ∂γ)
      = ∫⁻ u in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j) ∂γ :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIocInt hnn
  have h2 : ∫ u in Set.Ioc (0 : ℝ) 1, (u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j) ∂γ
      = ∫ u in Set.Icc (0 : ℝ) 1, (u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j) ∂γ :=
    (MeasureTheory.integral_Icc_eq_integral_Ioc' hγatom).symm
  rw [← h1, h2, psi_integral f hf γ hγ0 hγfin hmom hγatom t ht0 m]

/-- Monotone convergence of the truncated kernels' lintegrals to the
Mellin lintegral `∫⁻ ofReal (u ^ (t - 1)) dγ` on `Ioc 0 1`. -/
theorem lintegral_tendsto (γ : Measure ℝ) (t : ℝ) (ht0 : 0 < t) :
    Tendsto (fun m => ∫⁻ u in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j) ∂γ) atTop
      (𝓝 (∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (u ^ (t - 1)) ∂γ)) := by
  have hmeas : ∀ m : ℕ, AEMeasurable
      (fun u => ENNReal.ofReal (u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j))
      (γ.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro m
    exact ((psi_cont t ht0 m).mono Set.Ioc_subset_Icc_self).aemeasurable
      measurableSet_Ioc |>.ennreal_ofReal
  have hmono : ∀ᵐ u ∂(γ.restrict (Set.Ioc (0 : ℝ) 1)), Monotone
      (fun m => ENNReal.ofReal (u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
    intro m₁ m₂ hm
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hu.1.le _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hm)
      (fun j _ _ => pow_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u) j)
  have htend : ∀ᵐ u ∂(γ.restrict (Set.Ioc (0 : ℝ) 1)), Tendsto
      (fun m => ENNReal.ofReal (u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j)) atTop
      (𝓝 (ENNReal.ofReal (u ^ (t - 1)))) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : (0 : ℝ) < u := hu.1
    have hid : ∀ m : ℕ, u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j
        = u ^ (t - 1) * (1 - (1 - u) ^ m) := by
      intro m
      have hgeo := geom_sum_mul (1 - u) m
      have huS : u * (∑ j ∈ Finset.range m, (1 - u) ^ j) = 1 - (1 - u) ^ m := by
        linarith [hgeo]
      have hsplit : u ^ t = u ^ (t - 1) * u := by
        calc u ^ t = u ^ ((t - 1) + 1) := by congr 1; ring
          _ = u ^ (t - 1) * u ^ (1 : ℝ) := Real.rpow_add hu0 _ _
          _ = u ^ (t - 1) * u := by rw [Real.rpow_one]
      rw [hsplit, mul_assoc, huS]
    have hlim : Tendsto (fun m => u ^ (t - 1) * (1 - (1 - u) ^ m)) atTop
        (𝓝 (u ^ (t - 1) * (1 - 0))) :=
      Tendsto.const_mul _ (Tendsto.sub tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)
          (by linarith [hu.1] : 1 - u < 1)))
    have hlim2 : Tendsto (fun m => u ^ (t - 1) * (1 - (1 - u) ^ m)) atTop
        (𝓝 (u ^ (t - 1))) := by
      have hzz : u ^ (t - 1) * (1 - 0) = u ^ (t - 1) := by ring
      rwa [hzz] at hlim
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (Filter.Tendsto.congr (fun m => (hid m).symm) hlim2)
  exact MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone hmeas hmono htend

/-- The small-`t` bound and integrability: for `0 < t < 1`,
`∫⁻ u ^ (t - 1) dγ ≤ f t` (hence `u ^ (t - 1)` is γ-integrable on
`Ioc 0 1`). -/
theorem key13_bound (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) (γ : Measure ℝ)
    (hγ0 : γ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hγfin : IsFiniteMeasure γ)
    (hmom : ∀ k : ℕ, f ((k : ℝ) + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ)
    (hγatom : γ {0} = 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (u ^ (t - 1)) ∂γ) ≤ ENNReal.ofReal (f t) ∧
    IntegrableOn (fun u : ℝ => u ^ (t - 1)) (Set.Ioc (0 : ℝ) 1) γ := by
  haveI := hγfin
  have hG' : (∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (u ^ (t - 1)) ∂γ)
      ≤ ENNReal.ofReal (f t) :=
    le_of_tendsto_of_tendsto (lintegral_tendsto γ t ht0) tendsto_const_nhds (Filter.Eventually.of_forall fun m => by
      show (∫⁻ u in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (u ^ t * ∑ j ∈ Finset.range m, (1 - u) ^ j) ∂γ)
        ≤ ENNReal.ofReal (f t)
      rw [psi_value f hf γ hγ0 hγfin hmom hγatom t ht0 m]
      exact ENNReal.ofReal_le_ofReal (by linarith [Dd_nonneg f hf m t ht0]))
  refine ⟨hG', ?_⟩
  refine ⟨?_, ?_⟩
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    intro u hu
    exact (Real.continuousAt_rpow_const u (t - 1) (Or.inl (ne_of_gt hu.1))).continuousWithinAt
  · rw [MeasureTheory.hasFiniteIntegral_iff_ofReal (by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
      exact Real.rpow_nonneg hu.1.le _)]
    exact lt_of_le_of_lt hG' ENNReal.ofReal_lt_top

/-- The atom of the base-`t` representing measure vanishes:
`γt {0} = 0` (route (a′) at base `t`: `Gamma0Aux.atom_zero_eq_of_moments_eq`
against the `u ↦ u ^ N` pushforward of the scale-`1/N` representing
measure, whose atom is `≤ 2 (-f' t) / N` by FTC). -/
theorem atom_at_base (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) (t : ℝ) (ht0 : 0 < t)
    (hftpos : 0 < f t) (γt : Measure ℝ) (hγt0 : γt (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmomt : ∀ k : ℕ, f (t + (k : ℝ)) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γt) :
    γt {0} = 0 := by
  have hγtfin : IsFiniteMeasure γt := by
    apply finite_of_moments hγt0 (c := f t) _ hftpos
    have h0 := hmomt 0
    simpa using h0
  haveI := hγtfin
  have hcd1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv f) (Set.Ioi 0) := by
    have h := Gamma0Aux.contDiffOn_iteratedDeriv' hf.1 1
    rwa [iteratedDeriv_one] at h
  have hdiffAt : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ f x :=
    fun x hx => (hf.1.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hx)
  have hbound : ∀ h : ℝ, 0 < h → f t - f (t + h) ≤ h * (-deriv f t) := by
    intro h hh
    have huIcc : Set.uIcc t (t + h) ⊆ Set.Ioi 0 := by
      intro s hs
      rw [Set.mem_uIcc] at hs
      rcases hs with hs | hs <;> exact Set.mem_Ioi.2 (by linarith [hs.1, ht0])
    have hFTC : f (t + h) - f t = ∫ s in t..(t + h), deriv f s := by
      refine (intervalIntegral.integral_deriv_eq_sub ?_ ?_).symm
      · intro s hs
        exact hdiffAt s (Set.mem_Ioi.1 (huIcc hs))
      · exact (hcd1.continuousOn.mono huIcc).intervalIntegrable
    have hInt : ∫ s in t..(t + h), (-deriv f s) = f t - f (t + h) := by
      rw [intervalIntegral.integral_neg, ← hFTC]
      ring
    rw [← hInt]
    calc ∫ s in t..(t + h), (-deriv f s)
        ≤ ∫ s in t..(t + h), (-deriv f t) := by
          apply intervalIntegral.integral_mono_on (by linarith : t ≤ t + h)
          · exact (hcd1.continuousOn.mono huIcc).neg.intervalIntegrable
          · exact intervalIntegrable_const
          · intro s hs
            exact Gamma0Aux.neg_deriv_antitone hf (Set.mem_Ioi.2 ht0)
              (Set.mem_Ioi.2 (by linarith [hs.1, ht0])) (by linarith [hs.1])
      _ = h * (-deriv f t) := by
          rw [intervalIntegral.integral_const]
          simp [smul_eq_mul]
  have key : ∀ N : ℕ, 1 ≤ N → (γt {0}).toReal ≤ 2 * (-deriv f t) / (N : ℝ) := by
    intro N hN
    have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    set aN : ℕ → ℝ := fun k => f (t + (k : ℝ) / (N : ℝ)) with haNdef
    have hausN : ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i
        * (j.choose i : ℝ) * aN (k + i) := by
      intro j k
      have h := hausdorff_hyp_gen f hf t ((1 : ℝ) / (N : ℝ)) ht0 (one_div_pos.2 hNposR) j k
      refine h.trans_eq (Finset.sum_congr rfl (fun i _ => ?_))
      simp only [haNdef]
      have harg : t + ((k + i : ℕ) : ℝ) * (1 / (N : ℝ)) = t + ((k + i : ℕ) : ℝ) / (N : ℝ) := by
        rw [mul_one_div]
      rw [harg]
    obtain ⟨γN, hγNsupp, hγNmom⟩ :=
      Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem
        aN hausN
    have hγNfin : IsFiniteMeasure γN := by
      apply finite_of_moments hγNsupp (c := f t) _ hftpos
      have h0 := hγNmom 0
      simp only [haNdef, Nat.cast_zero, zero_div, add_zero] at h0
      exact h0
    haveI := hγNfin
    have hγNrestr : γN.restrict (Set.Icc (0 : ℝ) 1) = γN :=
      Measure.restrict_eq_self_of_ae_mem (MeasureTheory.mem_ae_iff.2 hγNsupp)
    set φ : ℝ → ℝ := fun u => u ^ N with hφdef
    set ν : Measure ℝ := Measure.map φ γN with hνdef
    have hφmeas : Measurable φ := (continuous_pow N).measurable
    have hνfin : IsFiniteMeasure ν := by
      refine ⟨?_⟩
      rw [hνdef, Measure.map_apply hφmeas MeasurableSet.univ, Set.preimage_univ]
      exact hγNfin.measure_univ_lt_top
    haveI := hνfin
    have hνsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [hνdef, Measure.map_apply hφmeas (measurableSet_Icc.compl)]
      apply le_antisymm _ bot_le
      refine le_trans (measure_mono ?_) (le_of_eq hγNsupp)
      intro u hu
      by_contra hcon
      simp only [Set.mem_compl_iff, not_not] at hcon
      obtain ⟨hu0, hu1⟩ := Set.mem_Icc.1 hcon
      exact hu (Set.mem_Icc.2 ⟨pow_nonneg hu0 N, pow_le_one₀ hu0 hu1⟩)
    have hνrestr : ν.restrict (Set.Icc (0 : ℝ) 1) = ν :=
      Measure.restrict_eq_self_of_ae_mem (MeasureTheory.mem_ae_iff.2 hνsupp)
    have hmomν : ∀ k : ℕ, ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂ν
        = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γt := by
      intro k
      have h1 : ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂ν = ∫ u, u ^ k ∂ν := by
        rw [hνrestr]
      rw [h1, hνdef, MeasureTheory.integral_map hφmeas.aemeasurable
        (continuous_pow k).aestronglyMeasurable]
      simp only [hφdef, ← pow_mul]
      have h2 : ∫ u, u ^ (N * k) ∂γN = ∫ u in Set.Icc (0 : ℝ) 1, u ^ (N * k) ∂γN := by
        rw [hγNrestr]
      rw [h2, ← hγNmom (N * k), ← hmomt k]
      congr 1
      simp only [haNdef]
      congr 1
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNposR
      push_cast
      field_simp
    have hatom : γt {0} = ν {0} :=
      Gamma0Aux.atom_zero_eq_of_moments_eq (fun k => (hmomν k).symm)
    have hνatom : ν {0} = γN {0} := by
      rw [hνdef, Measure.map_apply hφmeas (measurableSet_singleton 0)]
      congr 1
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hφdef]
      show u ^ N = 0 ↔ u = 0
      exact pow_eq_zero_iff (by omega : N ≠ 0)
    have hγNmass : (γN (Set.Icc (0 : ℝ) 1)).toReal = f t := by
      have h0 := hγNmom 0
      simp only [haNdef, Nat.cast_zero, zero_div, add_zero, pow_zero] at h0
      rw [h0, MeasureTheory.setIntegral_const]
      simp [MeasureTheory.measureReal_def]
    have hI1 : ∫ u in Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂γN = f t := by
      rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, smul_eq_mul,
        mul_one]
      exact hγNmass
    have hIu : ∫ u in Set.Icc (0 : ℝ) 1, u ∂γN = f (t + 1 / (N : ℝ)) := by
      have h1 := hγNmom 1
      simp only [haNdef, Nat.cast_one, pow_one] at h1
      exact h1.symm
    have hIsub : ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ∂γN = f t - f (t + 1 / (N : ℝ)) := by
      have hInt1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (0 : ℝ) 1) γN :=
        integrableOn_const
      have hIntu : IntegrableOn (fun u : ℝ => u) (Set.Icc (0 : ℝ) 1) γN := by
        apply intOn_of_continuous_bounded _ (1 : ℝ) zero_le_one
        · intro u hu
          rw [Real.norm_eq_abs, abs_of_nonneg hu.1]
          exact hu.2
        · fun_prop
      rw [← hI1, ← hIu]
      exact MeasureTheory.integral_sub hInt1 hIntu
    have hhalf : (γN (Set.Icc (0 : ℝ) (1 / 2))).toReal
        ≤ 2 * ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ∂γN := by
      have hInt : IntegrableOn (fun u : ℝ => 1 - u) (Set.Icc (0 : ℝ) 1) γN := by
        apply intOn_of_continuous_bounded _ (1 : ℝ) zero_le_one
        · intro u hu
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
          linarith [hu.1]
        · fun_prop
      have hstep1 : ∫ u in Set.Icc (0 : ℝ) (1 / 2), (1 - u) ∂γN
          ≤ ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ∂γN := by
        apply MeasureTheory.setIntegral_mono_set hInt _ _
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
          exact sub_nonneg.mpr hu.2
        · exact Filter.Eventually.of_forall (fun u hu =>
            Set.Icc_subset_Icc le_rfl (by norm_num) hu)
      have hstep2 : (1 / 2 : ℝ) * (γN (Set.Icc (0 : ℝ) (1 / 2))).toReal
          ≤ ∫ u in Set.Icc (0 : ℝ) (1 / 2), (1 - u) ∂γN := by
        have hcc : ∫ u in Set.Icc (0 : ℝ) (1 / 2), (1 / 2 : ℝ) ∂γN
            = (1 / 2 : ℝ) * (γN (Set.Icc (0 : ℝ) (1 / 2))).toReal := by
          rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, smul_eq_mul,
            mul_comm]
        rw [← hcc]
        apply MeasureTheory.setIntegral_mono_on integrableOn_const (hInt.mono_set (Set.Icc_subset_Icc le_rfl (by norm_num : (1/2:ℝ) ≤ 1))) measurableSet_Icc
        intro u hu
        show (1 / 2 : ℝ) ≤ 1 - u
        linarith [hu.2]
      linarith
    have hatom_le : (γt {0}).toReal ≤ (γN (Set.Icc (0 : ℝ) (1 / 2))).toReal := by
      rw [hatom, hνatom]
      have hle : γN {0} ≤ γN (Set.Icc (0 : ℝ) (1 / 2)) :=
        measure_mono (Set.singleton_subset_iff.2 ⟨le_refl 0, by norm_num⟩)
      exact ENNReal.toReal_mono (measure_ne_top γN _) hle
    have hFN : f t - f (t + 1 / (N : ℝ)) ≤ (1 / (N : ℝ)) * (-deriv f t) := by
      have h := hbound (1 / (N : ℝ)) (one_div_pos.2 hNposR)
      rwa [show t + 1 / (N : ℝ) = t + (1 / (N : ℝ)) by ring] at h
    calc (γt {0}).toReal ≤ (γN (Set.Icc (0 : ℝ) (1 / 2))).toReal := hatom_le
      _ ≤ 2 * ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ∂γN := hhalf
      _ = 2 * (f t - f (t + 1 / (N : ℝ))) := by rw [hIsub]
      _ ≤ 2 * ((1 / (N : ℝ)) * (-deriv f t)) := by
          apply mul_le_mul_of_nonneg_left hFN (by norm_num : (0 : ℝ) ≤ 2)
      _ = 2 * (-deriv f t) / (N : ℝ) := by ring
  have hle0 : (γt {0}).toReal ≤ 0 := by
    have htend : Tendsto (fun N : ℕ => 2 * (-deriv f t) / ((N : ℝ) + 1)) atTop (𝓝 0) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (2 * (-deriv f t))).comp
        (tendsto_add_atTop_nat 1)
      refine h.congr (fun N => ?_)
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall fun N => by
      have h := key (N + 1) (by omega)
      have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [hcast] at h
      exact h)
  have hfin : γt {0} ≠ ⊤ := measure_ne_top γt {0}
  have : (γt {0}).toReal = 0 := le_antisymm hle0 (ENNReal.toReal_nonneg)
  rw [ENNReal.toReal_eq_zero_iff] at this
  rcases this with h | h
  · exact h
  · exact absurd h hfin

/-- The differences vanish: `Δ^m f t → 0` for `0 < f t`
(`Δ^m f t = ∫ (1 - u) ^ m dγt` and `(1 - u) ^ m → 0` γt-a.e. since
`γt {0} = 0`). -/
theorem Dd_tendsto_zero (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) (t : ℝ) (ht0 : 0 < t)
    (hftpos : 0 < f t) :
    Tendsto (fun m => Dd f m t) atTop (𝓝 0) := by
  have haus : ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i
      * (j.choose i : ℝ) * f (t + ((k + i : ℕ) : ℝ)) := by
    intro j k
    have h := hausdorff_hyp_gen f hf t 1 ht0 one_pos j k
    refine h.trans_eq (Finset.sum_congr rfl (fun i _ => ?_))
    congr 1
    congr 1
    rw [mul_one]
  obtain ⟨γt, hγt0, hmomt⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem
      (fun k => f (t + (k : ℝ))) haus
  have hγtfin : IsFiniteMeasure γt := by
    apply finite_of_moments hγt0 (c := f t) _ hftpos
    have h0 := hmomt 0
    simpa using h0
  haveI := hγtfin
  have hγtatom : γt {0} = 0 := atom_at_base f hf t ht0 hftpos γt hγt0 hmomt
  have hDint : ∀ m : ℕ, Dd f m t = ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ m ∂γt := by
    intro m
    have hexp : ∀ u : ℝ, (1 - u) ^ m
        = ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) * (-1) ^ i) * u ^ i := by
      intro u
      have h := add_pow (-u) (1 : ℝ) m
      rw [show (-u) + 1 = 1 - u by ring] at h
      rw [h]
      apply Finset.sum_congr rfl
      intro i _
      have hneg : (-u) ^ i = (-1) ^ i * u ^ i := by
        rw [← mul_pow, neg_one_mul]
      rw [hneg, one_pow, mul_one]
      ring
    have hInt : ∀ i : ℕ, IntegrableOn (fun u : ℝ => ((m.choose i : ℝ) * (-1) ^ i) * u ^ i)
        (Set.Icc (0 : ℝ) 1) γt := by
      intro i
      apply intOn_of_continuous_bounded _ ((m.choose i : ℝ)) (Nat.cast_nonneg _)
      · intro u hu
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
        have hu1 : |u| ≤ 1 := by
          rw [abs_of_nonneg hu.1]
          exact hu.2
        calc (m.choose i : ℝ) * |u| ^ i ≤ (m.choose i : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg u) hu1) (Nat.cast_nonneg _)
          _ = (m.choose i : ℝ) := by simp
      · fun_prop
    have hsum : ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ m ∂γt
        = ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) * (-1) ^ i) * f (t + (i : ℝ)) := by
      have hEq : (fun u => (1 - u) ^ m) =ᵐ[γt.restrict (Set.Icc (0 : ℝ) 1)]
          (fun u => ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) * (-1) ^ i) * u ^ i) := by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu using hexp u
      rw [MeasureTheory.integral_congr_ae hEq, MeasureTheory.integral_finsetSum _
        (fun i _ => hInt i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [MeasureTheory.integral_const_mul, ← hmomt i]
    rw [hsum, Dd]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hfin_restr : IsFiniteMeasure (γt.restrict (Set.Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_of_le γt Measure.restrict_le_self
  have hT : Tendsto (fun m : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ m ∂γt) atTop
      (𝓝 (∫ u in Set.Icc (0 : ℝ) 1, (0 : ℝ) ∂γt)) := by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro n
      exact (by fun_prop : Continuous fun u : ℝ => (1 - u) ^ n).aestronglyMeasurable
    · exact integrable_const 1
    · intro n
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs, abs_pow]
      have hu1 : |1 - u| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
        linarith [hu.1]
      exact pow_le_one₀ (abs_nonneg _) hu1
    · have hne : ∀ᵐ u ∂γt, u ≠ 0 := by
        rw [MeasureTheory.ae_iff]
        have hset : {u : ℝ | ¬ u ≠ 0} = {0} := by
          ext u
          simp
        rw [hset]
        exact hγtatom
      have hne' : ∀ᵐ u ∂(γt.restrict (Set.Icc (0 : ℝ) 1)), u ≠ 0 := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hne] with u hu _ using hu
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc, hne'] with u hu hu0
      have hu0' : (0 : ℝ) < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)
        (by linarith [hu0'] : 1 - u < 1)
  rw [MeasureTheory.integral_zero] at hT
  exact Filter.Tendsto.congr (fun m => (hDint m).symm) hT

/-- CONV-SMALLX core: for `0 < t < 1`, `u ^ (t - 1)` is γ-integrable on
`Ioc 0 1` and `f t = ∫ u ^ (t - 1) dγ`. -/
theorem key13 (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) (γ : Measure ℝ)
    (hγ0 : γ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hγfin : IsFiniteMeasure γ)
    (hmom : ∀ k : ℕ, f ((k : ℝ) + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    IntegrableOn (fun u : ℝ => u ^ (t - 1)) (Set.Ioc (0 : ℝ) 1) γ ∧
    f t = ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (t - 1) ∂γ := by
  haveI := hγfin
  have hγatom : γ {0} = 0 :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_gamma_zero
      f hf γ hγ0 hγfin hmom
  obtain ⟨hG', hInt⟩ := key13_bound f hf γ hγ0 hγfin hmom hγatom t ht0 ht1
  refine ⟨hInt, ?_⟩
  by_cases hft : f t = 0
  · -- Degenerate case: `f 1 ≤ f t = 0` forces `γ = 0`.
    have hf1 : f 1 ≤ 0 := by
      have hanti := cm_antitone hf (Set.mem_Ioi.2 ht0) (Set.mem_Ioi.2 one_pos) ht1.le
      rw [hft] at hanti
      exact hanti
    have hmass : (γ (Set.Icc (0 : ℝ) 1)).toReal = f 1 := by
      have h0 := hmom 0
      simp only [Nat.cast_zero, zero_add, pow_zero] at h0
      rw [h0, MeasureTheory.setIntegral_const]
      simp [MeasureTheory.measureReal_def]
    have hIcc0 : γ (Set.Icc (0 : ℝ) 1) = 0 := by
      have h : (γ (Set.Icc (0 : ℝ) 1)).toReal = 0 := by
        rw [hmass]
        exact le_antisymm hf1 (cm_nonneg hf 1 one_pos)
      rw [ENNReal.toReal_eq_zero_iff] at h
      rcases h with h | h
      · exact h
      · exact absurd h (measure_ne_top γ _)
    have huniv : γ Set.univ = 0 := by
      have hunion : γ Set.univ ≤ γ (Set.Icc (0 : ℝ) 1) + γ (Set.Icc (0 : ℝ) 1)ᶜ := by
        conv_lhs => rw [← Set.union_compl_self (Set.Icc (0 : ℝ) 1)]
        exact measure_union_le _ _
      rw [hIcc0, hγ0, add_zero] at hunion
      exact le_antisymm hunion bot_le
    have hrestr0 : γ.restrict (Set.Ioc (0 : ℝ) 1) = 0 := by
      apply le_antisymm _ bot_le
      have hle : γ.restrict (Set.Ioc (0 : ℝ) 1) ≤ γ := Measure.restrict_le_self
      have h2 : γ.restrict (Set.Ioc (0 : ℝ) 1) Set.univ ≤ γ Set.univ :=
        hle Set.univ
      rw [huniv] at h2
      have huniv' : γ.restrict (Set.Ioc (0 : ℝ) 1) Set.univ = 0 := le_antisymm h2 bot_le
      exact (Measure.measure_univ_eq_zero.1 huniv').le
    rw [hft, hrestr0]
    simp
  · have hftpos : 0 < f t := lt_of_le_of_ne (cm_nonneg hf t ht0) (Ne.symm hft)
    have hΔ := Dd_tendsto_zero f hf t ht0 hftpos
    have hvalId : (∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (u ^ (t - 1)) ∂γ)
        = ENNReal.ofReal (f t) := by
      have hlim : Tendsto (fun m => ENNReal.ofReal (f t - Dd f m t)) atTop
          (𝓝 (ENNReal.ofReal (f t))) := by
        have h1 : Tendsto (fun m => f t - Dd f m t) atTop (𝓝 (f t - 0)) :=
          tendsto_const_nhds.sub hΔ
        have h2 : f t - 0 = f t := sub_zero _
        rw [h2] at h1
        exact (ENNReal.continuous_ofReal.tendsto _).comp h1
      exact tendsto_nhds_unique (lintegral_tendsto γ t ht0)
        (Filter.Tendsto.congr (fun m => (psi_value f hf γ hγ0 hγfin hmom hγatom t ht0 m).symm) hlim)
    have hBochner : ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (t - 1) ∂γ
        = (∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (u ^ (t - 1)) ∂γ).toReal := by
      apply MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        exact Real.rpow_nonneg hu.1.le _
      · exact hInt.aestronglyMeasurable
    rw [hBochner, hvalId, ENNReal.toReal_ofReal (cm_nonneg hf t ht0)]

/-- Node evaluation over `Icc 0 1` for a general integrand that is
nonnegative on `Icc 0 1` (the `eval_Ioc_aux` route over `Icc`; all
nodes lie in `Icc 0 1`, so no indicator appears). -/
theorem eval_Icc_aux (m : ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (φ : ℝ → ℝ)
    (hφnn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ u)
    (hφsm : AEStronglyMeasurable φ
      ((∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m)).restrict
        (Set.Icc 0 1))) :
    ∫ u in Set.Icc (0 : ℝ) 1, φ u
        ∂(∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m))
      = ∑ k ∈ Finset.range (m + 1), w k * φ ((k : ℝ) / m) := by
  classical
  calc ∫ u in Set.Icc (0 : ℝ) 1, φ u
          ∂(∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m))
      = (∫⁻ u, ENNReal.ofReal (φ u)
          ∂((∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m)).restrict
            (Set.Icc 0 1))).toReal := by
        apply MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
          exact hφnn u hu
        · exact hφsm
    _ = (∑ k ∈ Finset.range (m + 1), (w k).toNNReal •
          (∫⁻ u, ENNReal.ofReal (φ u)
            ∂(if ((k : ℝ) / m) ∈ Set.Icc (0 : ℝ) 1 then Measure.dirac ((k : ℝ) / m)
              else 0))).toReal := by
        congr 1
        rw [gamma_restrict_Icc, MeasureTheory.lintegral_finsetSum_measure]
        apply Finset.sum_congr rfl
        intro k _
        rw [MeasureTheory.lintegral_smul_measure]
    _ = ∑ k ∈ Finset.range (m + 1), w k * φ ((k : ℝ) / m) := by
        rw [ENNReal.toReal_sum]
        · apply Finset.sum_congr rfl
          intro k hk
          rw [if_pos (node_mem_Icc m k hk), MeasureTheory.lintegral_dirac,
            ENNReal.toReal_smul, ENNReal.toReal_ofReal (hφnn _ (node_mem_Icc m k hk)),
            NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hw k)]
        · intro k hk
          rw [if_pos (node_mem_Icc m k hk), MeasureTheory.lintegral_dirac, ENNReal.smul_def,
            smul_eq_mul]
          exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top

/-- Clause (2) at small `x`: the fractional moments of the approximants
converge. Truncation at `δ`: `ĝ u = (max u δ) ^ (x - 1)` is continuous
(CONV-WEAK applies), the γ-side defect is `≤ δ ^ (x - z) f z`, and the
approximant-side defect is `≤ D_m δ ^ (x - 1) + δ ^ (x - z) S_m(z)` with
`z = x / 2`, closed by `Sm_bound` and `Dm_tendsto`. -/
theorem smallx_tendsto (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) (γ : Measure ℝ)
    (hγ0 : γ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hγfin : IsFiniteMeasure γ)
    (hmom : ∀ k : ℕ, f ((k : ℝ) + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ)
    (hγatom : γ {0} = 0) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun m => ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂(pwMuX f 1 m)) atTop
      (𝓝 (∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂γ)) := by
  haveI := hγfin
  obtain ⟨hIntx, hGx⟩ := key13 f hf γ hγ0 hγfin hmom x hx0 hx1
  set z : ℝ := x / 2 with hzdef
  have hz0 : 0 < z := by linarith
  have hzx : z < x := by linarith
  have hz1 : z < 1 := by linarith
  obtain ⟨hIntz, hGz⟩ := key13 f hf γ hγ0 hγfin hmom z hz0 hz1
  have hSm : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.range (m + 1), w1 f m k * ((k : ℝ) / m) ^ (z - 1)
      ≤ 2 ^ (1 - z) * f z :=
    fun m hm => Sm_bound f hf γ hγ0 hγfin hmom hγatom z hz0 hz1 (le_of_eq hGz.symm) hIntz m hm
  have hDm := Dm_tendsto f hf γ hγ0 hγfin hmom hγatom
  have hfz : 0 ≤ f z := cm_nonneg hf z hz0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hδlt1, hδsmall⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      δ ^ (x - z) * (2 ^ (1 - z) * f z + f z) < ε / 3 := by
    have hC : ContinuousAt (fun u : ℝ => u ^ (x - z) * (2 ^ (1 - z) * f z + f z)) 0 :=
      (Real.continuousAt_rpow_const 0 (x - z) (Or.inr (sub_pos.mpr hzx).le)).mul
        continuousAt_const
    rw [Metric.continuousAt_iff] at hC
    obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := hC (ε / 3) (by positivity)
    refine ⟨min (δ₀ / 2) (1 / 2), by positivity, by
      have hle : min (δ₀ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      linarith, ?_⟩
    have hdist := hδ₀ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ min (δ₀ / 2) (1 / 2))]
      have hle : min (δ₀ / 2) (1 / 2) ≤ δ₀ / 2 := min_le_left _ _
      linarith)
    have h0 : (0 : ℝ) ^ (x - z) * (2 ^ (1 - z) * f z + f z) = 0 := by
      rw [Real.zero_rpow (ne_of_gt (sub_pos.mpr hzx)), zero_mul]
    rw [h0, Real.dist_eq, sub_zero] at hdist
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (add_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hfz) hfz))] at hdist
    exact hdist
  set g : ℝ → ℝ := fun u => u ^ (x - 1) with hgdef
  set ĝ : ℝ → ℝ := fun u => (max u δ) ^ (x - 1) with hĝdef
  have hĝcont : ContinuousOn ĝ (Set.Icc (0 : ℝ) 1) :=
    (continuous_id.max continuous_const).continuousOn.rpow_const
      (fun u _ => Or.inl (ne_of_gt (lt_of_lt_of_le hδpos (le_max_right u δ))))
  have hĝnn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ĝ u :=
    fun u _ => Real.rpow_nonneg (le_trans hδpos.le (le_max_right u δ)) _
  have hĝle : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ĝ u ≤ g u := by
    intro u hu
    show (max u δ) ^ (x - 1) ≤ u ^ (x - 1)
    exact Real.rpow_le_rpow_of_nonpos hu.1 (le_max_left u δ) (by linarith)
  have hdiff_bound : ∀ u ∈ Set.Ioc (0 : ℝ) 1, g u - ĝ u ≤ δ ^ (x - z) * u ^ (z - 1) := by
    intro u hu
    by_cases hδu : δ ≤ u
    · have hmax : max u δ = u := max_eq_left hδu
      have hgg : g u - ĝ u = 0 := by
        show u ^ (x - 1) - (max u δ) ^ (x - 1) = 0
        rw [hmax, sub_self]
      rw [hgg]
      exact mul_nonneg (Real.rpow_nonneg hδpos.le _) (Real.rpow_nonneg hu.1.le _)
    · have hδu' : u < δ := not_le.mp hδu
      have hmax : max u δ = δ := max_eq_right hδu'.le
      have hsplit : g u = u ^ (z - 1) * u ^ (x - z) := by
        show u ^ (x - 1) = u ^ (z - 1) * u ^ (x - z)
        rw [← Real.rpow_add hu.1]
        congr 1
        ring
      have hstep : u ^ (x - z) ≤ δ ^ (x - z) :=
        Real.rpow_le_rpow hu.1.le hδu'.le (sub_pos.mpr hzx).le
      have hĝnn' : 0 ≤ ĝ u := Real.rpow_nonneg (le_trans hδpos.le (le_max_right u δ)) _
      calc g u - ĝ u ≤ g u := sub_le_self _ hĝnn'
        _ = u ^ (z - 1) * u ^ (x - z) := hsplit
        _ ≤ u ^ (z - 1) * δ ^ (x - z) :=
            mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hu.1.le _)
        _ = δ ^ (x - z) * u ^ (z - 1) := by ring
  have hĝInt : IntegrableOn ĝ (Set.Ioc (0 : ℝ) 1) γ := by
    have hIcc : IntegrableOn ĝ (Set.Icc (0 : ℝ) 1) γ := by
      apply intOn_of_continuous_bounded _ (δ ^ (x - 1)) (Real.rpow_nonneg hδpos.le _)
      · intro u _
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
          (le_trans hδpos.le (le_max_right u δ)) _)]
        show (max u δ) ^ (x - 1) ≤ δ ^ (x - 1)
        exact Real.rpow_le_rpow_of_nonpos hδpos (le_max_right u δ) (by linarith)
      · exact hĝcont
    exact hIcc.mono_set Set.Ioc_subset_Icc_self
  have hγside : |∫ u in Set.Icc (0 : ℝ) 1, ĝ u ∂γ
        - ∫ u in Set.Ioc (0 : ℝ) 1, g u ∂γ| ≤ δ ^ (x - z) * f z := by
    have hIccIoc : ∫ u in Set.Icc (0 : ℝ) 1, ĝ u ∂γ
        = ∫ u in Set.Ioc (0 : ℝ) 1, ĝ u ∂γ :=
      MeasureTheory.integral_Icc_eq_integral_Ioc' hγatom
    have hsub : ∫ u in Set.Ioc (0 : ℝ) 1, g u ∂γ - ∫ u in Set.Ioc (0 : ℝ) 1, ĝ u ∂γ
        = ∫ u in Set.Ioc (0 : ℝ) 1, (g u - ĝ u) ∂γ :=
      (MeasureTheory.integral_sub hIntx hĝInt).symm
    have hbound2 : ∫ u in Set.Ioc (0 : ℝ) 1, (g u - ĝ u) ∂γ ≤ δ ^ (x - z) * f z := by
      have h2 : ∫ u in Set.Ioc (0 : ℝ) 1, (g u - ĝ u) ∂γ
          ≤ ∫ u in Set.Ioc (0 : ℝ) 1, δ ^ (x - z) * u ^ (z - 1) ∂γ :=
        MeasureTheory.setIntegral_mono_on (hIntx.sub hĝInt) (hIntz.const_mul _)
          measurableSet_Ioc hdiff_bound
      rwa [MeasureTheory.integral_const_mul, ← hGz] at h2
    have hnn2 : 0 ≤ ∫ u in Set.Ioc (0 : ℝ) 1, (g u - ĝ u) ∂γ :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioc
        (fun u hu => sub_nonneg.mpr (hĝle u hu))
    rw [hIccIoc]
    have hdiffInt : ∫ u in Set.Ioc (0 : ℝ) 1, ĝ u ∂γ - ∫ u in Set.Ioc (0 : ℝ) 1, g u ∂γ
        = -∫ u in Set.Ioc (0 : ℝ) 1, (g u - ĝ u) ∂γ := by
      rw [← hsub]
      ring
    have hP : (0 : ℝ) ≤ δ ^ (x - z) * f z :=
      mul_nonneg (Real.rpow_nonneg hδpos.le _) hfz
    rw [hdiffInt, abs_neg, abs_le]
    exact ⟨by linarith [hnn2, hP], hbound2⟩
  have hμside : ∀ m : ℕ, 1 ≤ m →
      |∫ u in Set.Icc (0 : ℝ) 1, ĝ u ∂(pwMuX f 1 m)
        - ∫ u in Set.Ioc (0 : ℝ) 1, g u ∂(pwMuX f 1 m)|
        ≤ w1 f m 0 * δ ^ (x - 1) + δ ^ (x - z) * (2 ^ (1 - z) * f z) := by
    intro m hm
    have hw1nn : ∀ k, 0 ≤ w1 f m k := fun k => w1_nonneg f hf m k
    have hAm : ∫ u in Set.Ioc (0 : ℝ) 1, g u ∂(pwMuX f 1 m)
        = ∑ k ∈ Finset.range (m + 1), w1 f m k * ((k : ℝ) / m) ^ (x - 1) := by
      show ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂(pwMuX f 1 m) = _
      rw [pwMuX_one]
      exact eval_Ioc_rpow m (w1 f m) hw1nn (x - 1) (sub_ne_zero.mpr (ne_of_lt hx1))
    have hĝm : ∫ u in Set.Icc (0 : ℝ) 1, ĝ u ∂(pwMuX f 1 m)
        = ∑ k ∈ Finset.range (m + 1), w1 f m k * ĝ ((k : ℝ) / m) := by
      rw [pwMuX_one]
      exact eval_Icc_aux m (w1 f m) hw1nn ĝ hĝnn
        (hĝcont.aestronglyMeasurable measurableSet_Icc)
    rw [hAm, hĝm]
    have hdiff : ∀ k : ℕ, |ĝ ((k : ℝ) / m) - ((k : ℝ) / m) ^ (x - 1)|
        ≤ (if k = 0 then δ ^ (x - 1) else δ ^ (x - z) * ((k : ℝ) / m) ^ (z - 1)) := by
      intro k
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_pos rfl]
        have hnode : ((0 : ℕ) : ℝ) / m = 0 := by simp
        rw [hnode]
        have hĝ0 : ĝ (0 : ℝ) = δ ^ (x - 1) := by
          show (max (0 : ℝ) δ) ^ (x - 1) = δ ^ (x - 1)
          rw [max_eq_right hδpos.le]
        rw [hĝ0, Real.zero_rpow (sub_ne_zero.mpr (ne_of_lt hx1)), sub_zero,
          abs_of_nonneg (Real.rpow_nonneg hδpos.le _)]
      · rw [if_neg hk0]
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
        have hnode_pos : (0 : ℝ) < (k : ℝ) / m :=
          div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)) hmpos
        by_cases hδk : δ ≤ (k : ℝ) / m
        · have hmax : max ((k : ℝ) / m) δ = (k : ℝ) / m := max_eq_left hδk
          have hgg : ĝ ((k : ℝ) / m) = ((k : ℝ) / m) ^ (x - 1) := by
            show (max ((k : ℝ) / m) δ) ^ (x - 1) = ((k : ℝ) / m) ^ (x - 1)
            rw [hmax]
          rw [hgg, sub_self, abs_zero]
          exact mul_nonneg (Real.rpow_nonneg hδpos.le _) (Real.rpow_nonneg hnode_pos.le _)
        · have hδk' : (k : ℝ) / m < δ := not_le.mp hδk
          have hmax : max ((k : ℝ) / m) δ = δ := max_eq_right hδk'.le
          have hĝk : ĝ ((k : ℝ) / m) = δ ^ (x - 1) := by
            show (max ((k : ℝ) / m) δ) ^ (x - 1) = δ ^ (x - 1)
            rw [hmax]
          rw [hĝk]
          have hsplit : ((k : ℝ) / m) ^ (x - 1)
              = ((k : ℝ) / m) ^ (z - 1) * ((k : ℝ) / m) ^ (x - z) := by
            rw [← Real.rpow_add hnode_pos]
            congr 1
            ring
          have hstep : ((k : ℝ) / m) ^ (x - z) ≤ δ ^ (x - z) :=
            Real.rpow_le_rpow hnode_pos.le hδk'.le (sub_pos.mpr hzx).le
          have hnn2 : (0 : ℝ) ≤ δ ^ (x - 1) := Real.rpow_nonneg hδpos.le _
          have hle : δ ^ (x - 1) - ((k : ℝ) / m) ^ (x - 1) ≤ 0 := by
            have h := Real.rpow_le_rpow_of_nonpos hnode_pos hδk'.le (by linarith : x - 1 ≤ 0)
            linarith
          rw [abs_of_nonpos hle]
          calc -((δ : ℝ) ^ (x - 1) - ((k : ℝ) / m) ^ (x - 1))
              = ((k : ℝ) / m) ^ (x - 1) - δ ^ (x - 1) := by ring
            _ ≤ ((k : ℝ) / m) ^ (x - 1) := sub_le_self _ hnn2
            _ = ((k : ℝ) / m) ^ (z - 1) * ((k : ℝ) / m) ^ (x - z) := hsplit
            _ ≤ ((k : ℝ) / m) ^ (z - 1) * δ ^ (x - z) :=
                mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hnode_pos.le _)
            _ = δ ^ (x - z) * ((k : ℝ) / m) ^ (z - 1) := by ring
    have hSm2 : ∑ k ∈ Finset.range (m + 1), w1 f m k *
          (if k = 0 then δ ^ (x - 1) else δ ^ (x - z) * ((k : ℝ) / m) ^ (z - 1))
        = w1 f m 0 * δ ^ (x - 1) + δ ^ (x - z) *
          ∑ k ∈ Finset.range (m + 1), w1 f m k * ((k : ℝ) / m) ^ (z - 1) := by
      have h1 : ∑ k ∈ Finset.range (m + 1), w1 f m k *
            (if k = 0 then δ ^ (x - 1) else δ ^ (x - z) * ((k : ℝ) / m) ^ (z - 1))
          = (∑ k ∈ Finset.range m, w1 f m (k + 1) *
              (δ ^ (x - z) * (((k + 1 : ℕ) : ℝ) / m) ^ (z - 1)))
            + w1 f m 0 * δ ^ (x - 1) := by
        rw [Finset.sum_range_succ',
          show (w1 f m 0 * (if (0 : ℕ) = 0 then δ ^ (x - 1)
              else δ ^ (x - z) * (((0 : ℕ) : ℝ) / m) ^ (z - 1))) = w1 f m 0 * δ ^ (x - 1) from by
            rw [if_pos rfl]]
        exact add_right_cancel_iff.mpr (Finset.sum_congr rfl (fun k _ => by
          rw [if_neg (Nat.succ_ne_zero k)]))
      have h2 : ∑ k ∈ Finset.range (m + 1), w1 f m k * ((k : ℝ) / m) ^ (z - 1)
          = (∑ k ∈ Finset.range m, w1 f m (k + 1) * (((k + 1 : ℕ) : ℝ) / m) ^ (z - 1)) := by
        rw [Finset.sum_range_succ']
        have h0 : w1 f m 0 * (((0 : ℕ) : ℝ) / m) ^ (z - 1) = 0 := by
          rw [Nat.cast_zero, zero_div, Real.zero_rpow (sub_ne_zero.mpr (ne_of_lt hz1)),
            mul_zero]
        rw [h0, add_zero]
      have e : ∀ k ∈ Finset.range m, w1 f m (k + 1) * (δ ^ (x - z) * (((k + 1 : ℕ) : ℝ) / m) ^ (z - 1))
          = δ ^ (x - z) * (w1 f m (k + 1) * (((k + 1 : ℕ) : ℝ) / m) ^ (z - 1)) :=
        fun k _ => by ring
      rw [h1, h2, Finset.sum_congr rfl e, ← Finset.mul_sum, add_comm]
    calc |∑ k ∈ Finset.range (m + 1), w1 f m k * ĝ ((k : ℝ) / m)
          - ∑ k ∈ Finset.range (m + 1), w1 f m k * ((k : ℝ) / m) ^ (x - 1)|
        = |∑ k ∈ Finset.range (m + 1), (w1 f m k * ĝ ((k : ℝ) / m)
            - w1 f m k * ((k : ℝ) / m) ^ (x - 1))| := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ k ∈ Finset.range (m + 1), |w1 f m k * ĝ ((k : ℝ) / m)
            - w1 f m k * ((k : ℝ) / m) ^ (x - 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (m + 1), w1 f m k *
            (if k = 0 then δ ^ (x - 1) else δ ^ (x - z) * ((k : ℝ) / m) ^ (z - 1)) := by
          apply Finset.sum_le_sum
          intro k _
          rw [← mul_sub, abs_mul, abs_of_nonneg (hw1nn k)]
          exact mul_le_mul_of_nonneg_left (hdiff k) (hw1nn k)
      _ = w1 f m 0 * δ ^ (x - 1) + δ ^ (x - z) *
            ∑ k ∈ Finset.range (m + 1), w1 f m k * ((k : ℝ) / m) ^ (z - 1) := hSm2
      _ ≤ w1 f m 0 * δ ^ (x - 1) + δ ^ (x - z) * (2 ^ (1 - z) * f z) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hSm m hm) (Real.rpow_nonneg hδpos.le _))
  have hmid : Tendsto (fun m => ∫ u in Set.Icc (0 : ℝ) 1, ĝ u ∂(pwMuX f 1 m)) atTop
      (𝓝 (∫ u in Set.Icc (0 : ℝ) 1, ĝ u ∂γ)) :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_weak
      f hf γ hγ0 hγfin hmom ĝ hĝcont
  rw [← Filter.eventually_atTop]
  filter_upwards [Filter.eventually_atTop.2 (Metric.tendsto_atTop.1 hmid (ε / 3) (by positivity)),
    Filter.eventually_atTop.2 (Metric.tendsto_atTop.1 (hDm.mul_const (δ ^ (x - 1))) (ε / 3)
      (by positivity)),
    Filter.eventually_atTop.2 ⟨1, fun m hm => hm⟩] with m hm1 hm2 hm3
  have hDm' : w1 f m 0 * δ ^ (x - 1) < ε / 3 := by
    have h2 := hm2
    rw [Real.dist_eq, zero_mul, sub_zero, abs_of_nonneg (mul_nonneg (w1_nonneg f hf m 0)
      (Real.rpow_nonneg hδpos.le _))] at h2
    exact h2
  have hδ2 : δ ^ (x - z) * (2 ^ (1 - z) * f z) < ε / 3 := by
    have hle : δ ^ (x - z) * (2 ^ (1 - z) * f z)
        ≤ δ ^ (x - z) * (2 ^ (1 - z) * f z + f z) :=
      mul_le_mul_of_nonneg_left (by linarith [hfz]) (Real.rpow_nonneg hδpos.le _)
    linarith [hδsmall]
  have hμ := hμside m hm3
  have hγ := hγside
  rw [Real.dist_eq] at hm1 ⊢
  calc |∫ u in Set.Ioc (0 : ℝ) 1, g u ∂(pwMuX f 1 m)
        - ∫ u in Set.Ioc (0 : ℝ) 1, g u ∂γ|
      ≤ |∫ u in Set.Ioc (0 : ℝ) 1, g u ∂(pwMuX f 1 m)
          - ∫ u in Set.Icc (0 : ℝ) 1, ĝ u ∂(pwMuX f 1 m)|
        + |∫ u in Set.Icc (0 : ℝ) 1, ĝ u ∂(pwMuX f 1 m)
          - ∫ u in Set.Icc (0 : ℝ) 1, ĝ u ∂γ|
        + |∫ u in Set.Icc (0 : ℝ) 1, ĝ u ∂γ
          - ∫ u in Set.Ioc (0 : ℝ) 1, g u ∂γ| := by
        have hsum : (∫ u in Set.Ioc (0 : ℝ) 1, g u ∂(pwMuX f 1 m)
            - ∫ u in Set.Icc (0 : ℝ) 1, ĝ u ∂(pwMuX f 1 m))
            + (∫ u in Set.Icc (0 : ℝ) 1, ĝ u ∂(pwMuX f 1 m)
            - ∫ u in Set.Icc (0 : ℝ) 1, ĝ u ∂γ)
            + (∫ u in Set.Icc (0 : ℝ) 1, ĝ u ∂γ
            - ∫ u in Set.Ioc (0 : ℝ) 1, g u ∂γ)
          = ∫ u in Set.Ioc (0 : ℝ) 1, g u ∂(pwMuX f 1 m)
            - ∫ u in Set.Ioc (0 : ℝ) 1, g u ∂γ := by ring
        rw [← hsum]
        exact le_trans (abs_add_le _ _) (add_le_add_left (abs_add_le _ _) _)
    _ < ε := by
        have e1 : |∫ u in Set.Ioc (0 : ℝ) 1, g u ∂(pwMuX f 1 m)
            - ∫ u in Set.Icc (0 : ℝ) 1, ĝ u ∂(pwMuX f 1 m)|
          = |∫ u in Set.Icc (0 : ℝ) 1, ĝ u ∂(pwMuX f 1 m)
            - ∫ u in Set.Ioc (0 : ℝ) 1, g u ∂(pwMuX f 1 m)| := abs_sub_comm _ _
        have hprod1 : 0 ≤ δ ^ (x - z) * f z :=
          mul_nonneg (Real.rpow_nonneg hδpos.le _) hfz
        have hprod2 : 0 ≤ δ ^ (x - z) * (2 ^ (1 - z) * f z) :=
          mul_nonneg (Real.rpow_nonneg hδpos.le _)
            (mul_nonneg (by positivity) hfz)
        linarith [hm1, hDm', hδ2, hμ, hγ, e1, hprod1, hprod2]


/-- The `x = 1` case of KEY-CONV R1: the approximant masses on `Ioc 0 1`
are `f 1 - D_m → f 1` (CONV-GAMMA0's `D_m → 0`), and clause (3) is the
`k = 0` moment. -/
theorem conv_at_one (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) (γ : Measure ℝ)
    (hγ0 : γ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hγfin : IsFiniteMeasure γ)
    (hmom : ∀ k : ℕ, f ((k : ℝ) + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ)
    (hγatom : γ {0} = 0) :
    Tendsto (fun m => ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((1 : ℝ) - 1) ∂(pwMuX f 1 m)) atTop
        (𝓝 (∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((1 : ℝ) - 1) ∂γ))
      ∧ f 1 = ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((1 : ℝ) - 1) ∂γ := by
  haveI := hγfin
  have h30 : ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((1 : ℝ) - 1) ∂γ = f 1 := by
    have e : ∀ u : ℝ, u ^ ((1 : ℝ) - 1) = (1 : ℝ) := by
      intro u
      simp only [sub_self, Real.rpow_zero]
    have h1 : ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((1 : ℝ) - 1) ∂γ
        = ∫ u in Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂γ := by
      rw [← MeasureTheory.integral_Icc_eq_integral_Ioc' hγatom]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun u _ => e u)
    have h0 := hmom 0
    simp only [Nat.cast_zero, zero_add, pow_zero] at h0
    rw [h1, MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, smul_eq_mul,
      mul_one]
    rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, smul_eq_mul,
      mul_one] at h0
    exact h0.symm
  refine ⟨?_, h30.symm⟩
  have hsumw : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), w1 f m k = f 1 := by
    intro m
    have hId := bernstein_id f γ hγfin hmom m (fun _ => (1 : ℝ))
    have hpt : ∀ u : ℝ, (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * u ^ k *
          (1 - u) ^ (m - k) * (fun _ => (1 : ℝ)) ((k : ℝ) / m)) = 1 := by
      intro u
      calc (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * u ^ k *
              (1 - u) ^ (m - k) * (fun _ => (1 : ℝ)) ((k : ℝ) / m))
          = ∑ k ∈ Finset.range (m + 1), u ^ k * (1 - u) ^ (m - k) * (m.choose k : ℝ) :=
            Finset.sum_congr rfl (fun k _ => by
              show (m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k) * (1 : ℝ) = _
              ring)
        _ = (u + (1 - u)) ^ m := (add_pow u (1 - u) m).symm
        _ = 1 := by rw [show u + (1 - u) = (1 : ℝ) by ring, one_pow]
    have hInt : ∫ u in Set.Icc (0 : ℝ) 1, (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * u ^ k *
          (1 - u) ^ (m - k) * (fun _ => (1 : ℝ)) ((k : ℝ) / m)) ∂γ = f 1 := by
      rw [MeasureTheory.integral_congr_ae (μ := γ.restrict (Set.Icc (0 : ℝ) 1))
        (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
            using hpt u)]
      have h0 := hmom 0
      simp only [Nat.cast_zero, zero_add, pow_zero] at h0
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
        MeasureTheory.measureReal_def] at h0 ⊢
      exact h0.symm
    rw [hInt] at hId
    simpa using hId.symm
  have hmass : ∀ m : ℕ, (pwMuX f 1 m) Set.univ = (f 1).toNNReal := by
    intro m
    rw [pwMuX_one, MeasureTheory.Measure.finsetSum_apply]
    have hper : ∀ k ∈ Finset.range (m + 1),
        ((w1 f m k).toNNReal • Measure.dirac ((k : ℝ) / m)) Set.univ = (w1 f m k).toNNReal := by
      intro k _
      rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.dirac_apply,
        Set.indicator_univ, Pi.one_apply, ENNReal.smul_one]
    rw [Finset.sum_congr rfl hper, ← ENNReal.coe_finset_sum,
      ← Real.toNNReal_sum_of_nonneg (fun k _ => w1_nonneg f hf m k), hsumw m]
  have hatom : ∀ m : ℕ, 1 ≤ m → (pwMuX f 1 m) {0} = (w1 f m 0).toNNReal := by
    intro m hm
    rw [pwMuX_one, MeasureTheory.Measure.finsetSum_apply]
    rw [Finset.sum_eq_single 0]
    · rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.dirac_apply]
      have e : ((0 : ℕ) : ℝ) / (m : ℝ) = (0 : ℝ) := by simp
      rw [e, Set.indicator_of_mem (show (0 : ℝ) ∈ ({0} : Set ℝ) by simp), Pi.one_apply,
        ENNReal.smul_one]
    · intro k _ hk0
      have hnode : ((k : ℝ) / m) ≠ 0 := by
        rw [div_ne_zero_iff]
        exact ⟨Nat.cast_ne_zero.2 hk0, Nat.cast_ne_zero.2 (by omega)⟩
      rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.dirac_apply,
        Set.indicator_of_notMem (by simpa using hnode), smul_zero]
    · intro hcon
      exact absurd (Finset.mem_range.2 (by omega)) hcon
  have hsupp : ∀ m : ℕ, (pwMuX f 1 m) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    intro m
    rw [pwMuX_one, MeasureTheory.Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.dirac_apply,
      Set.indicator_of_notMem (fun h => (Set.mem_compl_iff _ _).1 h (node_mem_Icc m k hk)),
        smul_zero]
  have hIoc : ∀ m : ℕ, 1 ≤ m → ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((1 : ℝ) - 1) ∂(pwMuX f 1 m)
      = f 1 - w1 f m 0 := by
    intro m hm
    have h1 : ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((1 : ℝ) - 1) ∂(pwMuX f 1 m)
        = ((pwMuX f 1 m) (Set.Ioc (0 : ℝ) 1)).toReal := by
      have e : ∀ u : ℝ, u ^ ((1 : ℝ) - 1) = (1 : ℝ) := by
        intro u
        simp only [sub_self, Real.rpow_zero]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun u _ => e u),
        MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, smul_eq_mul,
        mul_one]
    rw [h1]
    have hdisj1 : Disjoint ({0} : Set ℝ) (Set.Ioc (0 : ℝ) 1) :=
      Set.disjoint_singleton_left.2 (fun h => lt_irrefl (0 : ℝ) (Set.mem_Ioc.1 h).1)
    have hdisj2 : Disjoint ({0} ∪ Set.Ioc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)ᶜ :=
      Set.disjoint_left.2 (fun u hu hu' => by
        rcases hu with hu | hu
        · simp only [Set.mem_singleton_iff] at hu
          subst hu
          exact hu' ⟨le_refl 0, zero_le_one⟩
        · exact hu' ⟨hu.1.le, hu.2⟩)
    have hU : Set.univ = {0} ∪ Set.Ioc (0 : ℝ) 1 ∪ (Set.Icc (0 : ℝ) 1)ᶜ := by
      ext u
      simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc,
        Set.mem_compl_iff, Set.mem_Icc, true_iff]
      by_cases hu0 : u = 0
      · exact Or.inl (Or.inl hu0)
      · by_cases huI : u ∈ Set.Icc (0 : ℝ) 1
        · exact Or.inl (Or.inr ⟨lt_of_le_of_ne huI.1 (Ne.symm hu0), huI.2⟩)
        · exact Or.inr huI
    have hdecomp : (pwMuX f 1 m) Set.univ
        = (pwMuX f 1 m) {0} + (pwMuX f 1 m) (Set.Ioc (0 : ℝ) 1) := by
      have hstep : (pwMuX f 1 m) Set.univ
          = (pwMuX f 1 m) {0} + (pwMuX f 1 m) (Set.Ioc (0 : ℝ) 1)
            + (pwMuX f 1 m) (Set.Icc (0 : ℝ) 1)ᶜ := by
        rw [hU, measure_union hdisj2 measurableSet_Icc.compl,
          measure_union hdisj1 measurableSet_Ioc]
      rw [hsupp m, add_zero] at hstep
      exact hstep
    have hfin1 : (pwMuX f 1 m) {0} ≠ ⊤ := by
      rw [hatom m hm]
      exact ENNReal.coe_ne_top
    have hfin2 : (pwMuX f 1 m) (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
      have hle : (pwMuX f 1 m) (Set.Ioc (0 : ℝ) 1) ≤ (pwMuX f 1 m) Set.univ :=
        measure_mono (Set.subset_univ _)
      rw [hmass m] at hle
      exact ne_top_of_le_ne_top ENNReal.coe_ne_top hle
    have ht1 : ((f 1).toNNReal : ℝ≥0∞).toReal = f 1 := by
      rw [ENNReal.coe_toReal, Real.coe_toNNReal _ (cm_nonneg hf 1 one_pos)]
    have ht2 : ((w1 f m 0).toNNReal : ℝ≥0∞).toReal = w1 f m 0 := by
      rw [ENNReal.coe_toReal, Real.coe_toNNReal _ (w1_nonneg f hf m 0)]
    have htoReal := congrArg ENNReal.toReal hdecomp
    rw [hmass m, ENNReal.toReal_add hfin1 hfin2, hatom m hm, ht1, ht2] at htoReal
    linarith
  have hlim : Tendsto (fun m => f 1 - w1 f m 0) atTop (𝓝 (f 1)) := by
    have h : Tendsto (fun m => f 1 - w1 f m 0) atTop (𝓝 (f 1 - 0)) :=
      tendsto_const_nhds.sub (Dm_tendsto f hf γ hγ0 hγfin hmom hγatom)
    simpa using h
  rw [h30]
  exact Filter.Tendsto.congr' (Filter.eventually_atTop.2 ⟨1, fun m hm => (hIoc m hm).symm⟩) hlim

/-- The `x > 1` case of KEY-CONV R1: clause (2) via CONV-LAPCONV at
base `1` and the node evaluation, clause (3) by `mellin_gt_one`. -/
theorem conv_gt_one (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) (γ : Measure ℝ)
    (hγ0 : γ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hγfin : IsFiniteMeasure γ)
    (hmom : ∀ k : ℕ, f ((k : ℝ) + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ)
    (hγatom : γ {0} = 0) (x : ℝ) (hx1 : 1 < x) :
    Tendsto (fun m => ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂(pwMuX f 1 m)) atTop
      (𝓝 (∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂γ)) := by
  haveI := hγfin
  have hGx1 : f x = ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂γ :=
    mellin_gt_one f hf γ hγ0 hγfin hmom hγatom x hx1
  rw [← hGx1]
  have hlim := Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_laplace_lim
    f hf 1 (x - 1) one_pos (by linarith : (0 : ℝ) < x - 1)
  have hfx : (1 : ℝ) + (x - 1) = x := by ring
  rw [hfx] at hlim
  refine Filter.Tendsto.congr (fun m => ?_) hlim
  rw [pwMuX_one]
  exact (eval_Ioc_rpow m (w1 f m) (fun k => w1_nonneg f hf m k) (x - 1)
    (by linarith : x - 1 ≠ 0)).symm

end Kyprianou.Ch09

theorem solution :
  ∀ (f : ℝ → ℝ) (γ : Measure ℝ),
    StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    γ (Set.Icc 0 1)ᶜ = 0 →
    IsFiniteMeasure γ →
    (∀ k : ℕ, f (k + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ) →
    ∀ x : ℝ, 0 < x → IntegrableOn (fun u : ℝ => u ^ (x - 1)) (Set.Ioc 0 1) γ ∧
      Tendsto (fun m : ℕ => ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂
        (∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
          (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) * f (1 + k + i))).toNNReal •
          Measure.dirac ((k : ℝ) / m))) atTop
        (𝓝 (∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂γ)) ∧
      f x = ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂γ := by
  intro f γ hf hγ0 hγfin hmom x hx0
  haveI := hγfin
  have hmom' : ∀ k : ℕ, f ((k : ℝ) + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ := by
    intro k
    simpa using hmom k
  have hγatom : γ {0} = 0 :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_gamma_zero
      f hf γ hγ0 hγfin hmom'
  rcases lt_trichotomy x 1 with h | h | h
  · exact Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_smallx
      f γ hf hγ0 hγfin hmom x hx0 h
  · subst h
    obtain ⟨hT, h3⟩ := Kyprianou.Ch09.conv_at_one f hf γ hγ0 hγfin hmom' hγatom
    exact ⟨Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_integrable_ge_one
      γ hγfin 1 le_rfl, hT, h3⟩
  · exact ⟨Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_integrable_ge_one
      γ hγfin x h.le, Kyprianou.Ch09.conv_gt_one f hf γ hγ0 hγfin hmom' hγatom x h,
      Kyprianou.Ch09.mellin_gt_one f hf γ hγ0 hγfin hmom' hγatom x h⟩
