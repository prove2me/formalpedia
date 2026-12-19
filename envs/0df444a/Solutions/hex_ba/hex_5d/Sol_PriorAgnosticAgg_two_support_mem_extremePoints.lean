-- Prove2me | solution 1 for PriorAgnosticAgg.two_support_mem_extremePoints
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:27:08.169535+00:00
-- url     : https://prove2.me/submissions/b72600bb-2bd6-487e-a9be-ccce83fa6421

import Mathlib

open MeasureTheory Set
open scoped NNReal ENNReal

namespace PriorAgnosticAgg

/-- A probability measure on `ℝ` that is not carried by any two points has three distinct points in
its support. -/
lemma exists_three_support (P : Measure ℝ) [IsProbabilityMeasure P] (h : ∀ a b : ℝ, P {a, b}ᶜ ≠ 0) :
    ∃ x₁ x₂ x₃ : ℝ, x₁ ∈ P.support ∧ x₂ ∈ P.support ∧ x₃ ∈ P.support ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
  have hP0 : P ≠ 0 := IsProbabilityMeasure.ne_zero P
  obtain ⟨x₁, h₁⟩ := Measure.nonempty_support hP0
  have key : ∀ a b : ℝ, ∃ x ∈ P.support, x ≠ a ∧ x ≠ b := by
    intro a b
    by_contra hc
    push Not at hc
    apply h a b
    refine measure_mono_null ?_ Measure.measure_compl_support
    intro x hx hxs
    rcases eq_or_ne x a with rfl | hxa
    · exact hx (by simp)
    · exact hx (by simp [hc x hxs hxa])
  obtain ⟨x₂, h₂, h21, -⟩ := key x₁ x₁
  obtain ⟨x₃, h₃, h31, h32⟩ := key x₁ x₂
  exact ⟨x₁, x₂, x₃, h₁, h₂, h₃, h21.symm, h31.symm, h32.symm⟩

lemma setIntegral_id_bounds (P : Measure ℝ) [IsFiniteMeasure P] (hid : Integrable (fun x : ℝ => x) P)
    (x δ : ℝ) :
    (x - δ) * P.real (Metric.ball x δ) ≤ ∫ y in Metric.ball x δ, y ∂P ∧
      ∫ y in Metric.ball x δ, y ∂P ≤ (x + δ) * P.real (Metric.ball x δ) := by
  have hm : MeasurableSet (Metric.ball x δ) := measurableSet_ball
  have hc : ∀ c : ℝ, ∫ _ in Metric.ball x δ, c ∂P = c * P.real (Metric.ball x δ) := by
    intro c; rw [setIntegral_const, smul_eq_mul, mul_comm]
  constructor
  · rw [← hc]
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hid.integrableOn hm ?_
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy; linarith [hy.1]
  · rw [← hc]
    refine setIntegral_mono_on hid.integrableOn (integrableOn_const (measure_ne_top _ _)) hm ?_
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy; linarith [hy.2]

/-- **Extreme points of the mean-constrained laws are supported on at most two points.**
Let `K(λ)` be the convex set of probability measures on `[0,1]` with mean `λ`. Every extreme point of
`K(λ)` (with respect to convex combinations with nonnegative real weights) is carried by at most two
points: `P({a, b}ᶜ) = 0` for some `a, b`. -/
theorem extremePoints_meanConstrained_two_support (lam : ℝ) (P : Measure ℝ)
    (hP : P ∈ Set.extremePoints ℝ≥0
      {Q : Measure ℝ | IsProbabilityMeasure Q ∧ Q (Set.Icc (0:ℝ) 1)ᶜ = 0 ∧ ∫ x, x ∂Q = lam}) :
    ∃ a b : ℝ, P {a, b}ᶜ = 0 := by
  obtain ⟨⟨hprob, hsupp, hmean⟩, hext⟩ := hP
  have := hprob
  by_contra hne
  push Not at hne
  obtain ⟨x₁, x₂, x₃, h₁, h₂, h₃, h12, h13, h23⟩ := exists_three_support P hne
  -- integrability of the identity
  have hae : ∀ᵐ x ∂P, x ∈ Set.Icc (0:ℝ) 1 := mem_ae_iff.mpr hsupp
  have hid : Integrable (fun x : ℝ => x) P :=
    Integrable.of_bound aestronglyMeasurable_id 1 (by
      filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2])
  -- three disjoint balls of positive mass
  set δ := min (min |x₁ - x₂| |x₁ - x₃|) |x₂ - x₃| / 3 with hδ
  have p12 := abs_pos.mpr (sub_ne_zero.mpr h12)
  have p13 := abs_pos.mpr (sub_ne_zero.mpr h13)
  have p23 := abs_pos.mpr (sub_ne_zero.mpr h23)
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have m1 := min_le_left (min |x₁ - x₂| |x₁ - x₃|) |x₂ - x₃|
  have m2 := min_le_right (min |x₁ - x₂| |x₁ - x₃|) |x₂ - x₃|
  have m3 := min_le_left |x₁ - x₂| |x₁ - x₃|
  have m4 := min_le_right |x₁ - x₂| |x₁ - x₃|
  have hd12 : 3 * δ ≤ |x₁ - x₂| := by rw [hδ]; linarith
  have hd13 : 3 * δ ≤ |x₁ - x₃| := by rw [hδ]; linarith
  have hd23 : 3 * δ ≤ |x₂ - x₃| := by rw [hδ]; linarith
  have disj : ∀ {x y : ℝ}, 3 * δ ≤ |x - y| → Disjoint (Metric.ball x δ) (Metric.ball y δ) := by
    intro x y hxy
    exact Metric.ball_disjoint_ball (by rw [Real.dist_eq]; linarith)
  set A₁ := Metric.ball x₁ δ with hA₁
  set A₂ := Metric.ball x₂ δ with hA₂
  set A₃ := Metric.ball x₃ δ with hA₃
  have mA₁ : MeasurableSet A₁ := measurableSet_ball
  have mA₂ : MeasurableSet A₂ := measurableSet_ball
  have mA₃ : MeasurableSet A₃ := measurableSet_ball
  have pos : ∀ {x : ℝ}, x ∈ P.support → 0 < P (Metric.ball x δ) := fun hx =>
    (Measure.mem_support_iff_forall _).mp hx _ (Metric.ball_mem_nhds _ hδ0)
  have posR : ∀ {x : ℝ}, x ∈ P.support → 0 < P.real (Metric.ball x δ) := fun hx =>
    ENNReal.toReal_pos (pos hx).ne' (measure_ne_top _ _)
  set q₁ := P.real A₁; set q₂ := P.real A₂; set q₃ := P.real A₃
  have hq₁ : 0 < q₁ := posR h₁
  have hq₂ : 0 < q₂ := posR h₂
  have hq₃ : 0 < q₃ := posR h₃
  set e₁ := ∫ y in A₁, y ∂P; set e₂ := ∫ y in A₂, y ∂P; set e₃ := ∫ y in A₃, y ∂P
  obtain ⟨b₂l, b₂u⟩ := setIntegral_id_bounds P hid x₂ δ
  obtain ⟨b₃l, b₃u⟩ := setIntegral_id_bounds P hid x₃ δ
  -- the perturbation coefficients
  set c₁ := q₂ * e₃ - q₃ * e₂
  set c₂ := q₃ * e₁ - q₁ * e₃
  set c₃ := q₁ * e₂ - q₂ * e₁
  have hc₁ : c₁ ≠ 0 := by
    rcases lt_or_gt_of_ne h23 with hlt | hgt
    · have h3 : x₃ - x₂ ≥ 3 * δ := by rw [abs_sub_comm, abs_of_pos (by linarith)] at hd23; linarith
      have : 0 < c₁ := by nlinarith [mul_le_mul_of_nonneg_left b₃l hq₂.le,
        mul_le_mul_of_nonneg_left b₂u hq₃.le, mul_pos hq₂ hq₃]
      exact this.ne'
    · have h3 : x₂ - x₃ ≥ 3 * δ := by rw [abs_of_pos (by linarith)] at hd23; linarith
      have : c₁ < 0 := by nlinarith [mul_le_mul_of_nonneg_left b₃u hq₂.le,
        mul_le_mul_of_nonneg_left b₂l hq₃.le, mul_pos hq₂ hq₃]
      exact this.ne
  set g : ℝ → ℝ := fun x => c₁ * A₁.indicator 1 x + c₂ * A₂.indicator 1 x + c₃ * A₃.indicator 1 x
    with hg
  have gm : Measurable g := by
    refine ((measurable_const.mul ?_).add (measurable_const.mul ?_)).add (measurable_const.mul ?_)
    · exact measurable_one.indicator mA₁
    · exact measurable_one.indicator mA₂
    · exact measurable_one.indicator mA₃
  have ind_le : ∀ (A : Set ℝ) (x : ℝ), |A.indicator (1 : ℝ → ℝ) x| ≤ 1 := by
    intro A x; by_cases hx : x ∈ A <;> simp [hx]
  have gb : ∀ x, |g x| ≤ |c₁| + |c₂| + |c₃| := by
    intro x
    have t1 := ind_le A₁ x; have t2 := ind_le A₂ x; have t3 := ind_le A₃ x
    calc |g x| ≤ |c₁ * A₁.indicator 1 x| + |c₂ * A₂.indicator 1 x| + |c₃ * A₃.indicator 1 x| :=
          abs_add_three _ _ _
      _ ≤ |c₁| + |c₂| + |c₃| := by
          rw [abs_mul, abs_mul, abs_mul]
          gcongr
          · nlinarith [abs_nonneg c₁]
          · nlinarith [abs_nonneg c₂]
          · nlinarith [abs_nonneg c₃]
  set ε : ℝ := 1 / (|c₁| + |c₂| + |c₃| + 1) with hε
  have hden : 0 < |c₁| + |c₂| + |c₃| + 1 := by positivity
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεg : ∀ t : ℝ, |t| ≤ ε → ∀ x, |t * g x| < 1 := by
    intro t ht x
    rw [abs_mul]
    have h1 : |t| * |g x| ≤ ε * (|c₁| + |c₂| + |c₃|) :=
      mul_le_mul ht (gb x) (abs_nonneg _) hε0.le
    have h2 : ε * (|c₁| + |c₂| + |c₃|) < 1 := by
      rw [hε, div_mul_eq_mul_div, one_mul, div_lt_one hden]; linarith
    linarith
  -- integrals of the perturbation
  have iInd : ∀ (A : Set ℝ), MeasurableSet A → Integrable (A.indicator (1 : ℝ → ℝ)) P :=
    fun A hA => (integrable_const (1:ℝ)).indicator hA
  have iIndX : ∀ (A : Set ℝ), MeasurableSet A → Integrable (A.indicator (fun x : ℝ => x)) P :=
    fun A hA => hid.indicator hA
  have int_g : ∫ x, g x ∂P = 0 := by
    have e : ∫ x, g x ∂P = c₁ * q₁ + c₂ * q₂ + c₃ * q₃ := by
      simp only [hg]
      rw [integral_add (f := fun x => c₁ * A₁.indicator 1 x + c₂ * A₂.indicator 1 x)
          (g := fun x => c₃ * A₃.indicator 1 x)
          (((iInd _ mA₁).const_mul _).add ((iInd _ mA₂).const_mul _)) ((iInd _ mA₃).const_mul _),
        integral_add (f := fun x => c₁ * A₁.indicator 1 x) (g := fun x => c₂ * A₂.indicator 1 x)
          ((iInd _ mA₁).const_mul _) ((iInd _ mA₂).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_indicator_one mA₁, integral_indicator_one mA₂, integral_indicator_one mA₃]
    rw [e]; simp only [c₁, c₂, c₃]; ring
  have gx : ∀ x, g x * x = c₁ * A₁.indicator (fun x : ℝ => x) x + c₂ * A₂.indicator (fun x : ℝ => x) x
      + c₃ * A₃.indicator (fun x : ℝ => x) x := by
    intro x
    simp only [hg]
    by_cases t1 : x ∈ A₁ <;> by_cases t2 : x ∈ A₂ <;> by_cases t3 : x ∈ A₃ <;> simp [t1, t2, t3] <;> ring
  have int_gx : ∫ x, g x * x ∂P = 0 := by
    have e : ∫ x, g x * x ∂P = c₁ * e₁ + c₂ * e₂ + c₃ * e₃ := by
      simp_rw [gx]
      rw [integral_add (f := fun x => c₁ * A₁.indicator (fun x : ℝ => x) x + c₂ * A₂.indicator (fun x : ℝ => x) x)
          (g := fun x => c₃ * A₃.indicator (fun x : ℝ => x) x)
          (((iIndX _ mA₁).const_mul _).add ((iIndX _ mA₂).const_mul _)) ((iIndX _ mA₃).const_mul _),
        integral_add (f := fun x => c₁ * A₁.indicator (fun x : ℝ => x) x)
          (g := fun x => c₂ * A₂.indicator (fun x : ℝ => x) x)
          ((iIndX _ mA₁).const_mul _) ((iIndX _ mA₂).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_indicator mA₁, integral_indicator mA₂, integral_indicator mA₃]
    rw [e]; simp only [c₁, c₂, c₃]; ring
  have gInt : Integrable g P :=
    Integrable.of_bound gm.aestronglyMeasurable (|c₁| + |c₂| + |c₃|)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact gb x)
  have gxInt : Integrable (fun x => g x * x) P := by
    simp_rw [gx]
    exact (((iIndX _ mA₁).const_mul _).add ((iIndX _ mA₂).const_mul _)).add ((iIndX _ mA₃).const_mul _)
  -- the perturbed measures
  have memK : ∀ t : ℝ, |t| ≤ ε →
      P.withDensity (fun x => ENNReal.ofReal (1 + t * g x)) ∈
        {Q : Measure ℝ | IsProbabilityMeasure Q ∧ Q (Set.Icc (0:ℝ) 1)ᶜ = 0 ∧ ∫ x, x ∂Q = lam} := by
    intro t ht
    have hpos : ∀ x, 0 ≤ 1 + t * g x := fun x => by
      have := hεg t ht x; rw [abs_lt] at this; linarith [this.1]
    have dm : Measurable (fun x => ENNReal.ofReal (1 + t * g x)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul gm))
    have dInt : Integrable (fun x => 1 + t * g x) P := (integrable_const _).add (gInt.const_mul t)
    refine ⟨⟨?_⟩, ?_, ?_⟩
    · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal dInt (Filter.Eventually.of_forall hpos),
        integral_add (integrable_const _) (gInt.const_mul t), integral_const_mul, int_g]
      simp
    · exact withDensity_absolutelyContinuous P _ hsupp
    · rw [integral_withDensity_eq_integral_toReal_smul dm
        (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
      have : ∀ x, (ENNReal.ofReal (1 + t * g x)).toReal • x = x + t * (g x * x) := by
        intro x; rw [ENNReal.toReal_ofReal (hpos x), smul_eq_mul]; ring
      simp_rw [this]
      rw [integral_add hid (gxInt.const_mul t), integral_const_mul, int_gx, hmean]
      ring
  have hPp := memK ε (by rw [abs_of_pos hε0])
  have hPm := memK (-ε) (by rw [abs_neg, abs_of_pos hε0])
  -- `P` is the midpoint of the two perturbations
  have hseg : P ∈ openSegment ℝ≥0 (P.withDensity (fun x => ENNReal.ofReal (1 + ε * g x)))
      (P.withDensity (fun x => ENNReal.ofReal (1 + -ε * g x))) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    have dm : ∀ t : ℝ, Measurable (fun x => ENNReal.ofReal (1 + t * g x)) := fun t =>
      ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul gm))
    ext s hs
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, withDensity_apply _ hs,
      withDensity_apply _ hs, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
      ← lintegral_const_mul _ (dm ε), ← lintegral_const_mul _ (dm (-ε)),
      ← lintegral_add_left ((dm ε).const_mul _)]
    have : ∀ x, ((1/2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 + ε * g x)
        + ((1/2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 + -ε * g x) = 1 := by
      intro x
      have a1 := hεg ε (by rw [abs_of_pos hε0]) x
      rw [abs_lt] at a1
      have hh : ((1/2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1/2) := by
        rw [← ENNReal.ofReal_coe_nnreal]; congr 1
      rw [hh, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
      have : 1/2 * (1 + ε * g x) + 1/2 * (1 + -ε * g x) = 1 := by ring
      rw [this, ENNReal.ofReal_one]
    simp_rw [this]
    simp
  have hEq := hext hPp hPm hseg
  -- evaluate on `A₁`
  have gA₁ : ∀ x ∈ A₁, g x = c₁ := by
    intro x hx
    have n2 : x ∉ A₂ := fun h => Set.disjoint_left.mp (disj hd12) hx h
    have n3 : x ∉ A₃ := fun h => Set.disjoint_left.mp (disj hd13) hx h
    simp [hg, hx, n2, n3]
  have hval : P.withDensity (fun x => ENNReal.ofReal (1 + ε * g x)) A₁ =
      ENNReal.ofReal (1 + ε * c₁) * P A₁ := by
    rw [withDensity_apply _ mA₁, setLIntegral_congr_fun mA₁ (fun x hx => by rw [gA₁ x hx]),
      setLIntegral_const]
  rw [hEq] at hval
  have hA0 : P A₁ ≠ 0 := (pos h₁).ne'
  have hAt : P A₁ ≠ ⊤ := measure_ne_top _ _
  have h1 : ENNReal.ofReal (1 + ε * c₁) = 1 := by
    exact (ENNReal.mul_left_inj hA0 hAt).mp (hval.symm.trans (one_mul _).symm)
  have h2 : 1 + ε * c₁ = 1 := by
    have hnn : 0 ≤ 1 + ε * c₁ := by
      have := hεg ε (by rw [abs_of_pos hε0]) x₁
      rw [gA₁ x₁ (Metric.mem_ball_self hδ0), abs_lt] at this; linarith [this.1]
    have := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal hnn, ENNReal.toReal_one] at this
  have : ε * c₁ = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact hε0.ne' h
  · exact hc₁ h


/-- A measure carried by two points is the corresponding combination of Dirac masses. -/
lemma eq_dirac_add_dirac (Q : Measure ℝ) (a b : ℝ) (hab : a ≠ b) (h : Q {a, b}ᶜ = 0) :
    Q = Q {a} • Measure.dirac a + Q {b} • Measure.dirac b := by
  calc Q = Q.restrict ({a} ∪ {b}) := by
        rw [← Set.insert_eq]; exact (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr h)).symm
    _ = Q.restrict {a} + Q.restrict {b} :=
        Measure.restrict_union (Set.disjoint_singleton.mpr hab) (measurableSet_singleton b)
    _ = _ := by rw [Measure.restrict_singleton, Measure.restrict_singleton]

/-- mass and mean of a probability measure carried by two points -/
lemma two_point_mass_mean (Q : Measure ℝ) [IsProbabilityMeasure Q] (a b : ℝ) (hab : a ≠ b)
    (h : Q {a, b}ᶜ = 0) :
    Q.real {a} + Q.real {b} = 1 ∧ ∫ x, x ∂Q = Q.real {a} * a + Q.real {b} * b := by
  have hQ := eq_dirac_add_dirac Q a b hab h
  have ha : Q {a} ≠ ⊤ := measure_ne_top _ _
  have hb : Q {b} ≠ ⊤ := measure_ne_top _ _
  constructor
  · have h1 : Q Set.univ = Q {a} + Q {b} := by
      conv_lhs => rw [hQ]
      simp
    have h2 := congrArg ENNReal.toReal h1
    rw [measure_univ, ENNReal.toReal_add ha hb] at h2
    simp only [ENNReal.toReal_one] at h2
    rw [measureReal_def, measureReal_def]; linarith
  · conv_lhs => rw [hQ]
    have i1 : Integrable (fun x : ℝ => x) (Q {a} • Measure.dirac a) :=
      (integrable_dirac (by simp)).smul_measure ha
    have i2 : Integrable (fun x : ℝ => x) (Q {b} • Measure.dirac b) :=
      (integrable_dirac (by simp)).smul_measure hb
    rw [integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul, measureReal_def, measureReal_def]

/-- **Two-point members of `K(λ)` are extreme.** -/
theorem two_support_mem_extremePoints (lam : ℝ) (P : Measure ℝ)
    (hK : P ∈ {Q : Measure ℝ | IsProbabilityMeasure Q ∧ Q (Set.Icc (0:ℝ) 1)ᶜ = 0 ∧ ∫ x, x ∂Q = lam})
    (a b : ℝ) (hab : P {a, b}ᶜ = 0) :
    P ∈ Set.extremePoints ℝ≥0
      {Q : Measure ℝ | IsProbabilityMeasure Q ∧ Q (Set.Icc (0:ℝ) 1)ᶜ = 0 ∧ ∫ x, x ∂Q = lam} := by
  refine ⟨hK, ?_⟩
  intro P₁ hP₁ P₂ hP₂ hseg
  obtain ⟨s, t, hs, ht, hst, hsum⟩ := hseg
  obtain ⟨hpr, -, hm⟩ := hK
  obtain ⟨hpr₁, -, hm₁⟩ := hP₁
  have := hpr; have := hpr₁
  -- `P₁` is carried by `{a, b}`
  have h₁ : P₁ {a, b}ᶜ = 0 := by
    have e := congrArg (fun μ : Measure ℝ => μ {a, b}ᶜ) hsum
    simp only [Measure.add_apply, Measure.smul_apply, hab] at e
    have hs' : ((s : ℝ≥0∞)) ≠ 0 := by exact_mod_cast hs.ne'
    have : (s : ℝ≥0∞) * P₁ {a, b}ᶜ = 0 := by
      rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul] at e
      exact le_antisymm (le_trans le_self_add e.le) bot_le
    exact (mul_eq_zero.mp this).resolve_left hs'
  rcases eq_or_ne a b with rfl | hne
  · -- one point: both are the Dirac mass at `a`
    have hd : ∀ (Q : Measure ℝ), IsProbabilityMeasure Q → Q {a, a}ᶜ = 0 → Q = Measure.dirac a := by
      intro Q hQ hQa
      have hQa' : Q {a}ᶜ = 0 := by simpa using hQa
      have hr : Q = Q.restrict {a} :=
        (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hQa')).symm
      rw [hr, Measure.restrict_singleton]
      have h1 : Q {a} = 1 := by
        have := measure_univ (μ := Q)
        rw [← measure_add_measure_compl (measurableSet_singleton a), hQa', add_zero] at this
        exact this
      rw [h1, one_smul]
    rw [hd P₁ hpr₁ h₁, hd P hpr hab]
  · obtain ⟨m, mn⟩ := two_point_mass_mean P a b hne hab
    obtain ⟨m₁, mn₁⟩ := two_point_mass_mean P₁ a b hne h₁
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hne.symm
    have ea : P₁.real {a} = P.real {a} := by
      have e1 : P₁.real {a} * (b - a) = b - lam := by rw [← hm₁, mn₁]; linear_combination b * m₁
      have e2 : P.real {a} * (b - a) = b - lam := by rw [← hm, mn]; linear_combination b * m
      exact mul_right_cancel₀ hba (e1.trans e2.symm)
    have eb : P₁.real {b} = P.real {b} := by linarith
    have ea' : P₁ {a} = P {a} := by
      rw [measureReal_def, measureReal_def] at ea
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ea
    have eb' : P₁ {b} = P {b} := by
      rw [measureReal_def, measureReal_def] at eb
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp eb
    rw [eq_dirac_add_dirac P₁ a b hne h₁, eq_dirac_add_dirac P a b hne hab, ea', eb']

/-- **Characterization of the extreme points of `K(λ)`.** A probability measure `P` on `[0,1]` with
mean `λ` is an extreme point of `K(λ)` if and only if it is carried by at most two points. -/
theorem mem_extremePoints_meanConstrained_iff (lam : ℝ) (P : Measure ℝ) :
    P ∈ Set.extremePoints ℝ≥0
        {Q : Measure ℝ | IsProbabilityMeasure Q ∧ Q (Set.Icc (0:ℝ) 1)ᶜ = 0 ∧ ∫ x, x ∂Q = lam} ↔
      (IsProbabilityMeasure P ∧ P (Set.Icc (0:ℝ) 1)ᶜ = 0 ∧ ∫ x, x ∂P = lam) ∧
        ∃ a b : ℝ, P {a, b}ᶜ = 0 := by
  constructor
  · intro h
    exact ⟨h.1, extremePoints_meanConstrained_two_support lam P h⟩
  · rintro ⟨hK, a, b, hab⟩
    exact two_support_mem_extremePoints lam P hK a b hab

end PriorAgnosticAgg

open PriorAgnosticAgg MeasureTheory Set in
theorem solution (lam : ℝ) (P : Measure ℝ)
    (hK : P ∈ {Q : Measure ℝ | IsProbabilityMeasure Q ∧ Q (Set.Icc (0:ℝ) 1)ᶜ = 0 ∧ ∫ x, x ∂Q = lam})
    (a b : ℝ) (hab : P {a, b}ᶜ = 0) :
    P ∈ Set.extremePoints ℝ≥0
      {Q : Measure ℝ | IsProbabilityMeasure Q ∧ Q (Set.Icc (0:ℝ) 1)ᶜ = 0 ∧ ∫ x, x ∂Q = lam} :=
  two_support_mem_extremePoints lam P hK a b hab
