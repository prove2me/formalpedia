-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_laplace_lim
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T01:40:06.379373+00:00
-- url     : https://prove2.me/submissions/e424cade-2bcd-4fdb-918e-283ca1954cb2

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
import Theorems.hex_45.hex_d6.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem
import Theorems.hex_7c.hex_5f.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentTendsto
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

/-- Identification at rational exponents: for `γ` the B2 representing
measure of `k ↦ f (x + k)`, `∫ u^(p/q) dγ = f (x + p/q)`. The bridge is
B2 applied to the step-`1/q` sequence: its measure `ν` and `γ` have the
same polynomial integrals (via `u ↦ u^q` on `ν`'s side), and Weierstrass
approximation of `u^(p/q)` on `[0, 1]` closes the identification, since
`(u^q)^(p/q) = u^p` and `∫ u^p dν = f (x + p/q)`. -/
theorem ident_rat (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f)
    (x : ℝ) (hx : 0 < x) (hfx : 0 < f x)
    (γ : Measure ℝ) (hγ0 : γ (Set.Icc 0 1)ᶜ = 0) (hγfin : IsFiniteMeasure γ)
    (hmom : ∀ k : ℕ, f (x + (k : ℝ)) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ)
    (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∫ u in Set.Icc (0 : ℝ) 1, u ^ ((p : ℝ) / (q : ℝ)) ∂γ
      = f (x + (p : ℝ) / (q : ℝ)) := by
  haveI := hγfin
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqR
  have hpq : (0 : ℝ) < (p : ℝ) / (q : ℝ) :=
    div_pos (Nat.cast_pos.2 (by omega)) hqR
  have hH : ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) *
      f (x + ((k + i : ℕ) : ℝ) / (q : ℝ)) := by
    intro j k
    have h := hausdorff_hyp_gen f hf x (1 / (q : ℝ)) hx (by positivity) j k
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    congr 1
    congr 1
    rw [mul_one_div]
  obtain ⟨ν, hν0, hνmom⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem
      (fun k => f (x + (k : ℝ) / (q : ℝ))) hH
  have hνfin : IsFiniteMeasure ν := finite_of_moments hν0 (c := f x) (by
    have h := hνmom 0
    simpa using h) hfx
  haveI := hνfin
  -- Polynomial integrals against γ and against ν (composed with `u^q`) agree.
  have hpolyid : ∀ P : ℝ[X], ∫ u in Set.Icc (0 : ℝ) 1, P.eval u ∂γ
      = ∫ u in Set.Icc (0 : ℝ) 1, P.eval (u ^ q) ∂ν := by
    intro P
    have hL : ∫ u in Set.Icc (0 : ℝ) 1, P.eval u ∂γ
        = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * f (x + (j : ℝ)) := by
      rw [poly_integral]
      apply Finset.sum_congr rfl
      intro j _
      rw [← hmom j]
    have hR : ∫ u in Set.Icc (0 : ℝ) 1, P.eval (u ^ q) ∂ν
        = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * f (x + (j : ℝ)) := by
      have hexp : (fun u : ℝ => P.eval (u ^ q))
          = (fun u => ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * u ^ (q * j)) := by
        funext u
        rw [Polynomial.eval_eq_sum_range]
        apply Finset.sum_congr rfl
        intro j _
        rw [← pow_mul]
      rw [hexp, integral_finset_sum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [integral_const_mul, ← hνmom (q * j)]
        show P.coeff j * f (x + ((q * j : ℕ) : ℝ) / (q : ℝ)) = P.coeff j * f (x + (j : ℝ))
        have e : ((q * j : ℕ) : ℝ) / (q : ℝ) = (j : ℝ) := by
          rw [Nat.cast_mul, div_eq_iff hqne]
          ring
        rw [e]
      · intro j _
        apply intOn_of_continuous_bounded (C := |P.coeff j|)
        · exact (continuous_const.mul (continuous_pow _)).continuousOn
        · exact abs_nonneg _
        · intro u hu
          obtain ⟨hu0, hu1⟩ := Set.mem_Icc.1 hu
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (pow_nonneg hu0 _)]
          calc |P.coeff j| * u ^ (q * j) ≤ |P.coeff j| * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ hu0 hu1) (abs_nonneg _)
            _ = |P.coeff j| := mul_one _
    rw [hL, hR]
  -- Uniform error bound when replacing an integrand by a close one.
  have herr : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (g₁ g₂ : ℝ → ℝ) (ε : ℝ),
      ContinuousOn g₁ (Set.Icc (0 : ℝ) 1) → ContinuousOn g₂ (Set.Icc (0 : ℝ) 1) →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, |g₁ u - g₂ u| ≤ ε) → 0 ≤ ε →
      ‖∫ u in Set.Icc (0 : ℝ) 1, g₁ u ∂ν - ∫ u in Set.Icc (0 : ℝ) 1, g₂ u ∂ν‖
        ≤ ε * ν.real Set.univ := by
    intro ν hνfin g₁ g₂ ε hg₁ hg₂ hbound hε0
    haveI := hνfin
    obtain ⟨C₁, hC₁⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hg₁
    obtain ⟨C₂, hC₂⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hg₂
    have hsub : ∫ u in Set.Icc (0 : ℝ) 1, g₁ u ∂ν
          - ∫ u in Set.Icc (0 : ℝ) 1, g₂ u ∂ν
        = ∫ u in Set.Icc (0 : ℝ) 1, (g₁ u - g₂ u) ∂ν := by
      rw [← integral_sub]
      · exact intOn_of_continuous_bounded hg₁ |C₁| (abs_nonneg _)
          (fun u hu => le_trans (hC₁ u hu) (le_abs_self _))
      · exact intOn_of_continuous_bounded hg₂ |C₂| (abs_nonneg _)
          (fun u hu => le_trans (hC₂ u hu) (le_abs_self _))
    rw [hsub]
    haveI : IsFiniteMeasure (ν.restrict (Set.Icc 0 1)) :=
      isFiniteMeasure_of_le ν Measure.restrict_le_self
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := ν.restrict (Set.Icc 0 1)) (f := fun u => g₁ u - g₂ u) (C := ε) (by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs]
      exact hbound u hu)
    refine hnorm.trans ?_
    have hreal : (ν.restrict (Set.Icc 0 1)).real Set.univ ≤ ν.real Set.univ := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
        Measure.restrict_apply_univ]
      exact (ENNReal.toReal_le_toReal
        (ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
          hνfin.measure_univ_lt_top))
        (ne_of_lt hνfin.measure_univ_lt_top)).2 (measure_mono (Set.subset_univ _))
    exact mul_le_mul_of_nonneg_left hreal hε0
  -- The squeeze: the identification holds to within `ε * (masses)` for all ε.
  have hkey : ∀ ε : ℝ, 0 < ε →
      |∫ u in Set.Icc (0 : ℝ) 1, u ^ ((p : ℝ) / (q : ℝ)) ∂γ - f (x + (p : ℝ) / (q : ℝ))|
        ≤ ε * (γ.real Set.univ + ν.real Set.univ) := by
    intro ε hε
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1
      (fun u => u ^ ((p : ℝ) / (q : ℝ))) (rpow_continuousOn hpq) ε hε
    have hB1 : ‖∫ u in Set.Icc (0 : ℝ) 1, u ^ ((p : ℝ) / (q : ℝ)) ∂γ
          - ∫ u in Set.Icc (0 : ℝ) 1, P.eval u ∂γ‖ ≤ ε * γ.real Set.univ := by
      refine herr γ _ _ ε (rpow_continuousOn hpq) P.continuous.continuousOn ?_ hε.le
      intro u hu
      show |u ^ ((p : ℝ) / (q : ℝ)) - P.eval u| ≤ ε
      rw [abs_sub_comm]
      exact le_of_lt (hP u hu)
    have hB2 : ‖∫ u in Set.Icc (0 : ℝ) 1, P.eval (u ^ q) ∂ν
          - ∫ u in Set.Icc (0 : ℝ) 1, u ^ p ∂ν‖ ≤ ε * ν.real Set.univ := by
      refine herr ν _ _ ε ((P.continuous.comp (continuous_pow q)).continuousOn)
        (continuous_pow p).continuousOn ?_ hε.le
      intro u hu
      show |P.eval (u ^ q) - u ^ p| ≤ ε
      obtain ⟨hu0, hu1⟩ := hu
      have huq : u ^ q ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hu0 q, pow_le_one₀ hu0 hu1⟩
      have h1 : |P.eval (u ^ q) - (u ^ q) ^ ((p : ℝ) / (q : ℝ))| < ε := hP (u ^ q) huq
      have h2 : (u ^ q) ^ ((p : ℝ) / (q : ℝ)) = u ^ p := by
        have e1 : (u ^ q) ^ ((p : ℝ) / (q : ℝ))
            = u ^ ((q : ℝ) * ((p : ℝ) / (q : ℝ))) := by
          rw [← Real.rpow_natCast u q, ← Real.rpow_mul hu0]
        rw [e1]
        have e2 : (q : ℝ) * ((p : ℝ) / (q : ℝ)) = (p : ℝ) := by
          rw [← mul_div_assoc, div_eq_iff hqne]
          ring
        rw [e2, Real.rpow_natCast]
      rw [h2] at h1
      exact le_of_lt h1
    have hmid : ∫ u in Set.Icc (0 : ℝ) 1, P.eval u ∂γ
        = ∫ u in Set.Icc (0 : ℝ) 1, P.eval (u ^ q) ∂ν := hpolyid P
    have hlast : ∫ u in Set.Icc (0 : ℝ) 1, u ^ p ∂ν
        = f (x + (p : ℝ) / (q : ℝ)) := (hνmom p).symm
    have hsplit : ∫ u in Set.Icc (0 : ℝ) 1, u ^ ((p : ℝ) / (q : ℝ)) ∂γ
          - f (x + (p : ℝ) / (q : ℝ))
        = (∫ u in Set.Icc (0 : ℝ) 1, u ^ ((p : ℝ) / (q : ℝ)) ∂γ
            - ∫ u in Set.Icc (0 : ℝ) 1, P.eval u ∂γ)
          + (∫ u in Set.Icc (0 : ℝ) 1, P.eval (u ^ q) ∂ν
            - ∫ u in Set.Icc (0 : ℝ) 1, u ^ p ∂ν) := by
      rw [hmid, hlast]; ring
    calc |∫ u in Set.Icc (0 : ℝ) 1, u ^ ((p : ℝ) / (q : ℝ)) ∂γ
          - f (x + (p : ℝ) / (q : ℝ))|
        = ‖(∫ u in Set.Icc (0 : ℝ) 1, u ^ ((p : ℝ) / (q : ℝ)) ∂γ
            - ∫ u in Set.Icc (0 : ℝ) 1, P.eval u ∂γ)
          + (∫ u in Set.Icc (0 : ℝ) 1, P.eval (u ^ q) ∂ν
            - ∫ u in Set.Icc (0 : ℝ) 1, u ^ p ∂ν)‖ := by
          rw [Real.norm_eq_abs, hsplit]
      _ ≤ ‖∫ u in Set.Icc (0 : ℝ) 1, u ^ ((p : ℝ) / (q : ℝ)) ∂γ
            - ∫ u in Set.Icc (0 : ℝ) 1, P.eval u ∂γ‖
          + ‖∫ u in Set.Icc (0 : ℝ) 1, P.eval (u ^ q) ∂ν
            - ∫ u in Set.Icc (0 : ℝ) 1, u ^ p ∂ν‖ := norm_add_le _ _
      _ ≤ ε * γ.real Set.univ + ε * ν.real Set.univ := add_le_add hB1 hB2
      _ = ε * (γ.real Set.univ + ν.real Set.univ) := by ring
  -- Let ε → 0.
  have hBnd : (0 : ℝ) ≤ γ.real Set.univ + ν.real Set.univ :=
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hle : |∫ u in Set.Icc (0 : ℝ) 1, u ^ ((p : ℝ) / (q : ℝ)) ∂γ
      - f (x + (p : ℝ) / (q : ℝ))| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hε' : (0 : ℝ) < ε / (γ.real Set.univ + ν.real Set.univ + 1) :=
      div_pos hε (by linarith)
    have h := hkey _ hε'
    refine h.trans ?_
    rw [zero_add]
    have hqq : (γ.real Set.univ + ν.real Set.univ)
        / (γ.real Set.univ + ν.real Set.univ + 1) ≤ 1 := by
      rw [div_le_one (by linarith : (0 : ℝ) < γ.real Set.univ + ν.real Set.univ + 1)]
      linarith
    calc ε / (γ.real Set.univ + ν.real Set.univ + 1)
          * (γ.real Set.univ + ν.real Set.univ)
        = ε * ((γ.real Set.univ + ν.real Set.univ)
            / (γ.real Set.univ + ν.real Set.univ + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hqq hε.le
      _ = ε := mul_one _
  have hzero : ∫ u in Set.Icc (0 : ℝ) 1, u ^ ((p : ℝ) / (q : ℝ)) ∂γ
      - f (x + (p : ℝ) / (q : ℝ)) = 0 :=
    abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))
  exact sub_eq_zero.1 hzero

end Kyprianou.Ch09

theorem solution :
  ∀ (f : ℝ → ℝ), StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    ∀ x θ : ℝ, 0 < x → 0 < θ →
      Tendsto (fun m => ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) * (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) * f (x + (k : ℝ) + (i : ℝ)))) * ((k : ℝ) / m) ^ θ) atTop (𝓝 (f (x + θ))) := by
  intro f hf x θ hx hθ
  -- B2-W2 data for a k = f (x + k) (for the mass clause in the zero case).
  have hH : ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) *
      f (x + ((k + i : ℕ) : ℝ)) := by
    intro j k
    have h := Kyprianou.Ch09.hausdorff_hyp_gen f hf x 1 hx one_pos j k
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    congr 1
    congr 1
    rw [mul_one]
  obtain ⟨_, hmassW, _⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentTendsto
      (fun k => f (x + (k : ℝ))) hH
  have hfxnn : 0 ≤ f x := by
    have h := hf.2 0 x hx
    simpa [iteratedDeriv_zero] using h
  by_cases hfx : f x = 0
  · -- Zero case: the approximant measures vanish (mass `f x = 0`).
    have hfθ : f (x + θ) = 0 := by
      have hnn : 0 ≤ f (x + θ) := by
        have h := hf.2 0 (x + θ) (by linarith)
        simpa [iteratedDeriv_zero] using h
      have hanti : AntitoneOn f (Set.Ioi 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) hf.1.continuousOn
        · rw [isOpen_Ioi.interior_eq]
          exact hf.1.differentiableOn (by simp)
        · intro y hy
          rw [isOpen_Ioi.interior_eq] at hy
          have h1 := hf.2 1 y hy
          rw [iteratedDeriv_one] at h1
          have h2 : (-1 : ℝ) ^ 1 * deriv f y = - deriv f y := by ring
          rw [h2] at h1
          exact neg_nonneg.1 h1
      have hle : f (x + θ) ≤ f x :=
        hanti (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 (by linarith)) (by linarith)
      rw [hfx] at hle
      exact le_antisymm hle hnn
    have hμ0 : ∀ m, Kyprianou.Ch09.pwMuX f x m = 0 := by
      intro m
      have hmass : Kyprianou.Ch09.pwMuX f x m Set.univ = (f x).toNNReal := by
        rw [Kyprianou.Ch09.pwMuX_eq]
        have h := hmassW m
        simpa using h
      rw [hfx] at hmass
      simp only [Real.toNNReal_zero, ENNReal.coe_zero] at hmass
      exact MeasureTheory.Measure.measure_univ_eq_zero.1 hmass
    have hsum0 : ∀ m, (∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
        (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
          f (x + (k : ℝ) + (i : ℝ)))) * ((k : ℝ) / m) ^ θ) = 0 := by
      intro m
      rw [← Kyprianou.Ch09.eval_rpow f hf x hx θ hθ m, hμ0 m,
        MeasureTheory.Measure.restrict_zero]
      exact integral_zero_measure _
    rw [hfθ]
    exact Filter.Tendsto.congr (fun m => (hsum0 m).symm) tendsto_const_nhds
  · -- Main case: `f x > 0`.
    have hfpos : 0 < f x := lt_of_le_of_ne hfxnn (Ne.symm hfx)
    obtain ⟨γ, hγ0, hγmom⟩ :=
      Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem
        (fun k => f (x + (k : ℝ))) hH
    have hγfin : IsFiniteMeasure γ := Kyprianou.Ch09.finite_of_moments hγ0 (c := f x) (by
      have h := hγmom 0
      simpa using h) hfpos
    -- Weak convergence of the approximant integrals to `∫ u^θ dγ`.
    have hweak : Tendsto (fun m => ∫ u in Set.Icc (0 : ℝ) 1, u ^ θ
          ∂(Kyprianou.Ch09.pwMuX f x m)) atTop
        (𝓝 (∫ u in Set.Icc (0 : ℝ) 1, u ^ θ ∂γ)) :=
      Kyprianou.Ch09.weak_gen f hf x hx γ hγ0 hγfin hγmom _
        (Kyprianou.Ch09.rpow_continuousOn hθ)
    -- Identification: a rational sequence `r n → θ` with `r n > θ / 2`.
    have hseq : ∀ n : ℕ, ∃ q : ℚ, max (θ - 1 / ((n : ℝ) + 1)) (θ / 2) < (q : ℝ)
        ∧ (q : ℝ) < θ + 1 / ((n : ℝ) + 1) := by
      intro n
      apply exists_rat_btwn
      refine max_lt ?_ ?_
      · have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    choose r hr using hseq
    have hr2 : ∀ n, θ / 2 < ((r n : ℚ) : ℝ) :=
      fun n => lt_of_le_of_lt (le_max_right _ _) (hr n).1
    have hrδ : ∀ n, |((r n : ℚ) : ℝ) - θ| < 1 / ((n : ℝ) + 1) := by
      intro n
      rw [abs_sub_lt_iff]
      constructor
      · have h := (hr n).2; linarith
      · have h := lt_of_le_of_lt (le_max_left _ _) (hr n).1; linarith
    have hrT : Tendsto (fun n => ((r n : ℚ) : ℝ)) atTop (𝓝 θ) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm, Real.norm_eq_abs]
      have h1 : |((r n : ℚ) : ℝ) - θ| < 1 / ((n : ℝ) + 1) := hrδ n
      have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 1)
        exact_mod_cast Nat.add_le_add_right hn 1
      linarith
    -- Dominated convergence in the exponent (bound `1` on `Icc 0 1`).
    have hF : Tendsto (fun n => ∫ u in Set.Icc (0 : ℝ) 1, u ^ ((r n : ℚ) : ℝ) ∂γ) atTop
        (𝓝 (∫ u in Set.Icc (0 : ℝ) 1, u ^ θ ∂γ)) := by
      apply MeasureTheory.tendsto_integral_of_dominated_convergence
        (bound := fun _ => (1 : ℝ))
      · intro n
        exact (Kyprianou.Ch09.rpow_continuousOn
          (lt_of_lt_of_le (by linarith : (0 : ℝ) < θ / 2) (hr2 n).le)).aestronglyMeasurable
            measurableSet_Icc
      · exact integrable_const 1
      · intro n
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu.1 _)]
        exact Real.rpow_le_one hu.1 hu.2
          (le_of_lt (lt_of_lt_of_le (by linarith : (0 : ℝ) < θ / 2) (hr2 n).le))
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
        by_cases hu0 : u = 0
        · have hconst : (fun n => (0 : ℝ) ^ ((r n : ℚ) : ℝ)) = fun _ => (0 : ℝ) := by
            funext n
            exact Real.zero_rpow
              (ne_of_gt (lt_of_lt_of_le (by linarith : (0 : ℝ) < θ / 2) (hr2 n).le))
          rw [hu0, hconst]
          simpa only [Real.zero_rpow hθ.ne'] using tendsto_const_nhds
        · have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
          have he : ∀ s : ℝ, u ^ s = Real.exp (Real.log u * s) :=
            fun s => Real.rpow_def_of_pos hupos s
          simp only [he]
          exact (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hrT)
    -- The identification along the rational sequence.
    have hEq : ∀ n, ∫ u in Set.Icc (0 : ℝ) 1, u ^ ((r n : ℚ) : ℝ) ∂γ
        = f (x + ((r n : ℚ) : ℝ)) := by
      intro n
      have hrpos : (0 : ℚ) < r n := by
        have h : (0 : ℝ) < ((r n : ℚ) : ℝ) :=
          lt_of_lt_of_le (by linarith : (0 : ℝ) < θ / 2) (hr2 n).le
        exact_mod_cast h
      have hnum : (0 : ℤ) < (r n).num := Rat.num_pos.mpr hrpos
      have hp1 : 1 ≤ (r n).num.natAbs := Int.natAbs_pos.2 (ne_of_gt hnum)
      have hq1 : 1 ≤ (r n).den := (r n).den_pos
      have hcast : ((r n : ℚ) : ℝ) = ((r n).num.natAbs : ℝ) / ((r n).den : ℝ) := by
        rw [Rat.cast_def]
        congr 1
        have h3 : ((r n).num.natAbs : ℤ) = (r n).num := Int.natAbs_of_nonneg hnum.le
        have h4 : (((r n).num.natAbs : ℤ) : ℝ) = (((r n).num : ℤ) : ℝ) := by
          exact_mod_cast h3
        rw [Int.cast_natCast] at h4
        exact h4.symm
      rw [hcast]
      exact Kyprianou.Ch09.ident_rat f hf x hx hfpos γ hγ0 hγfin hγmom _ _ hp1 hq1
    have hG : Tendsto (fun n => f (x + ((r n : ℚ) : ℝ))) atTop (𝓝 (f (x + θ))) := by
      have hcont : ContinuousAt f (x + θ) :=
        hf.1.continuousOn.continuousAt (isOpen_Ioi.mem_nhds (Set.mem_Ioi.2 (by linarith)))
      exact hcont.tendsto.comp (tendsto_const_nhds.add hrT)
    have hId : ∫ u in Set.Icc (0 : ℝ) 1, u ^ θ ∂γ = f (x + θ) := by
      have hfun : (fun n => ∫ u in Set.Icc (0 : ℝ) 1, u ^ ((r n : ℚ) : ℝ) ∂γ)
          = (fun n => f (x + ((r n : ℚ) : ℝ))) := funext hEq
      rw [hfun] at hF
      exact tendsto_nhds_unique hF hG
    rw [hId] at hweak
    exact Filter.Tendsto.congr (fun m => Kyprianou.Ch09.eval_rpow f hf x hx θ hθ m) hweak
