-- Prove2me | solution 3 for Kyprianou.Ch09.stageC_completeChapterNine
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-12-02T12:13:44.692009+00:00
-- url     : https://prove2.me/submissions/9ed99fed-3e8b-44c9-bdf5-a70c554092c5

/-
  SOLUTION FILE — platform DISPROOF submission for card
  Kyprianou.Ch09.stageC_completeChapterNine
  (https://prove2.me/theorems/95009433-e00c-454e-9d32-64bb62b03171).

  The parent card is the 16-fold conjunction of the Chapter 9 source
  certificates. Its seventh conjunct, `certificate_result_9_8.{v}`, is
  definitionally `appellMeanValue.{v}`, i.e. the function-form statement
  `B1.lemma98_appellMeanValue_Statement` built on the hypothesis family
  `B1.IsAppellUpTo`. That conjunct is FALSE: Mathlib's `deriv` returns the
  junk value 0 at a point of non-differentiability, so `Q (k+1)` may carry an
  undetected upward jump at any zero of `Q k`, and the shifted evaluation
  `Q n (x + Y)` then detects the jump. This is the machine-checked
  countermodel recorded on the child card
  Kyprianou.Ch09.stageC_result_9_8 (accepted disproofs 5b098ce1 by ytako6706
  and de7f0b27 by pageman); here the construction is transported from the
  child level to the parent level through the conjunction-extraction
  correspondence, and rebuilt on a one-point probability space
  `PUnit.{v+1}` so that it works for every target universe `v`.

  Countermodel (for every universe v): Omega = PUnit.{v+1} with the Dirac
  probability measure, Y = 0, n = 2, and
    Q_0 = 1,  Q_1 = x,  Q_2 = x^2 + 1 on {x > 0},  Q_2 = x^2 on {x <= 0}.
  The ladder `deriv (Q 2) x = 2 * Q 1 x` holds for x > 0 and x < 0 by
  genuine differentiation, and at x = 0 by the junk value 0 = 2 * Q 1 0.
  Centring holds since Q_1(0) = Q_2(0) = 0. But at x = 1 the shifted
  evaluation lands on the shifted branch: E[Q_2(1 + Y)] = Q_2(1) = 2 != 1.
  Hence the conjunction is false.

  sorry-free; axiom audit targets {propext, Classical.choice, Quot.sound}.
  Local parity: Lean v4.33.1 + Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/
import Mathlib
import Definitions.hex_a4.hex_ad.Def_Kyprianou_Ch09_SourceCertificates
set_option autoImplicit false

open MeasureTheory
open scoped Topology

namespace Kyprianou.Ch09.ParentFalsifier

universe w

/-- One-point probability space in any target universe. -/
noncomputable def Pone : MeasureTheory.Measure PUnit.{w + 1} :=
  MeasureTheory.Measure.dirac PUnit.unit

instance Pone_probability : MeasureTheory.IsProbabilityMeasure Pone where
  measure_univ := by simp [Pone]

/-- The constant zero random variable. -/
def Yzero : PUnit.{w + 1} → ℝ := fun _ => 0

/-- The shifted-family countermodel: the genuine Appell polynomials for
`Y ≡ 0` are `Q_1 = x` and `Q_2 = x^2`; the branch on `x > 0` carries the
undetected upward shift `+1`, invisible to the ladder because the ladder
constraint is vacuous (junk) exactly at the zero `x = 0` of `Q_1`. -/
noncomputable def counterQ : ℕ → ℝ → ℝ := fun k x =>
  if k = 0 then (1 : ℝ)
  else if k = 1 then x
  else if 0 < x then x ^ 2 + 1 else x ^ 2

theorem counterQ0 : ∀ x : ℝ, counterQ 0 x = 1 := by
  intro x; simp [counterQ]

theorem counterQ1 : counterQ 1 = fun x => x := by
  funext x; simp [counterQ]

theorem counterQ2_zero : counterQ 2 0 = 0 := by simp [counterQ]

theorem counterQ1_deriv : ∀ x : ℝ, deriv (counterQ 1) x = (1 : ℝ) * counterQ 0 x := by
  intro x
  rw [counterQ1, counterQ0, (hasDerivAt_id' x).deriv, one_mul]

/-- `counterQ 2` is discontinuous at the zero of `Q_1`, hence not
differentiable there; `deriv` then takes its junk value `0`. -/
theorem counterQ2_not_diff : ¬ DifferentiableAt ℝ (counterQ 2) 0 := by
  intro h
  have hcont : ContinuousAt (counterQ 2) 0 := h.continuousAt
  have hseq : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop
      (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := by
    intro n
    positivity
  have hval : ∀ n : ℕ, counterQ 2 ((1 : ℝ) / ((n : ℝ) + 1))
      = ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 + 1 := by
    intro n
    simp only [counterQ,
      if_neg (by decide : ¬ ((2 : ℕ) = 0)),
      if_neg (by decide : ¬ ((2 : ℕ) = 1)),
      if_pos (hpos n)]
  have h0 : counterQ 2 0 = 0 := counterQ2_zero
  have hlimf : Filter.Tendsto
      (fun n : ℕ => counterQ 2 ((1 : ℝ) / ((n : ℝ) + 1))) Filter.atTop
      (𝓝 (counterQ 2 0)) := hcont.tendsto.comp hseq
  have hlim : Filter.Tendsto
      (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 + 1) Filter.atTop
      (𝓝 ((0 : ℝ) ^ 2 + 1)) := by
    have hc : Continuous (fun z : ℝ => z ^ 2 + 1) :=
      Continuous.add (continuous_pow 2) continuous_const
    exact hc.continuousAt.tendsto.comp hseq
  have heq : (fun n : ℕ => counterQ 2 ((1 : ℝ) / ((n : ℝ) + 1)))
      =ᶠ[Filter.atTop] (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 + 1) :=
    Filter.Eventually.of_forall (fun n => hval n)
  have hcon : (0 : ℝ) = 1 := by
    have h2 := tendsto_nhds_unique (hlimf.congr' heq) hlim
    rw [h0] at h2
    rw [show ((0 : ℝ) ^ 2 + 1) = 1 from by norm_num] at h2
    exact h2
  exact absurd hcon (by simp)

theorem counterQ2_deriv : ∀ x : ℝ, deriv (counterQ 2) x = (2 : ℝ) * counterQ 1 x := by
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [deriv_zero_of_not_differentiableAt counterQ2_not_diff]
    show (0 : ℝ) = (2 : ℝ) * (0 : ℝ)
    rw [mul_zero]
  · rcases lt_or_lt_iff_ne.mpr (Ne.symm hx) with hxpos | hxneg
    · -- 0 < x: the function agrees with z ↦ z^2 + 1 near x
      have hopen : IsOpen {z : ℝ | 0 < z} := isOpen_Ioi
      have he : counterQ 2 =ᶠ[𝓝 x] (fun z => z ^ 2 + 1) := by
        filter_upwards [hopen.eventually_mem hxpos] with z hz
        simp only [counterQ,
          if_neg (by decide : ¬ ((2 : ℕ) = 0)),
          if_neg (by decide : ¬ ((2 : ℕ) = 1)),
          if_pos hz]
      have hd : HasDerivAt (counterQ 2) ((2 : ℝ) * x ^ (2 - 1)) x :=
        HasDerivAt.congr_of_eventuallyEq ((hasDerivAt_pow 2 x).add_const 1) he
      rw [hd.deriv]
      norm_num [counterQ1]
    · -- x < 0: the function agrees with z ↦ z^2 near x
      have hopen : IsOpen {z : ℝ | z < 0} := isOpen_Iio
      have he : counterQ 2 =ᶠ[𝓝 x] (fun z => z ^ 2) := by
        filter_upwards [hopen.eventually_mem hxneg] with z hz
        simp only [counterQ,
          if_neg (by decide : ¬ ((2 : ℕ) = 0)),
          if_neg (by decide : ¬ ((2 : ℕ) = 1)),
          if_neg (fun hc : (0 : ℝ) < z => lt_irrefl (0 : ℝ) (lt_trans hc hz))]
      have hd : HasDerivAt (counterQ 2) ((2 : ℝ) * x ^ (2 - 1)) x :=
        HasDerivAt.congr_of_eventuallyEq (hasDerivAt_pow 2 x) he
      rw [hd.deriv]
      norm_num [counterQ1]

/-- The shifted evaluation detects the jump: E[Q_2(1 + Y)] = 2 ≠ 1. -/
theorem counterFail :
    (∫ ω, counterQ 2 ((1 : ℝ) + Yzero ω) ∂Pone) ≠ (1 : ℝ) ^ 2 := by
  have heq : (fun ω => counterQ 2 ((1 : ℝ) + Yzero ω)) = fun _ => (2 : ℝ) := by
    funext ω
    simp [Yzero, counterQ]
    norm_num
  rw [heq]
  simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul]
  norm_num

/-- The countermodel family satisfies the source hypothesis family
`B1.IsAppellUpTo` at n = 2. -/
theorem counterFamily :
    B1.IsAppellUpTo Pone Yzero 2 counterQ := by
  refine ⟨counterQ0, ?_, ?_⟩
  · intro k hk x
    match k, hk with
    | 0, _ =>
      simpa only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, Nat.add_zero, zero_add] using
        counterQ1_deriv x
    | 1, _ =>
      rw [show (((1 : ℕ) : ℝ) + 1 : ℝ) = 2 from by norm_num]
      exact counterQ2_deriv x
    | k + 2, hk =>
      exact absurd (Nat.lt_of_lt_of_le hk (Nat.le_add_left 2 k))
        (Nat.lt_irrefl (k + 2))
  · intro k hk1 hk
    match k, hk1, hk with
    | 0, h1, _ => exact absurd h1 (Nat.not_succ_le_zero 0)
    | 1, _, _ =>
      have heq : (fun ω => counterQ 1 (Yzero ω)) = fun _ => (0 : ℝ) := by
        funext ω
        simp [counterQ1, Yzero]
      rw [heq]
      exact ⟨integrable_const 0, by
        simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ,
          smul_eq_mul]
        norm_num⟩
    | k + 3, _, h2 =>
      exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le h2) (Nat.le_add_left 3 k))
        (Nat.lt_irrefl (k + 3))
    | 2, _, _ =>
      have heq : (fun ω => counterQ 2 (Yzero ω)) = fun _ => (0 : ℝ) := by
        funext ω
        simp [Yzero, counterQ]
      rw [heq]
      exact ⟨integrable_const 0, by
        simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ,
          smul_eq_mul]
        norm_num⟩

/-- The countermodel refutes the published function-form statement of
Lemma 9.8 on this probability space. -/
theorem not_lemma98_dirac :
    ¬ B1.lemma98_appellMeanValue_Statement Pone := by
  intro h
  have hmoment : Integrable (fun ω => Yzero ω ^ 2) Pone := by
    have heqint : (fun ω => Yzero ω ^ 2) = fun _ => (0 : ℝ) := by
      funext ω
      simp [Yzero]
    rw [heqint]
    exact integrable_const _
  refine counterFail (h Yzero measurable_const 2 (by decide)
    (Filter.Eventually.of_forall (fun ω => by simp [Yzero])) hmoment counterQ
    counterFamily 1)

/-- The seventh conjunct of the parent card is false. -/
theorem not_certificate_result_9_8 :
    ¬ Kyprianou.Ch09.certificate_result_9_8.{w} := by
  intro h
  have h' : ∀ {Ω : Type w} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure P],
      Kyprianou.Ch09.B1.lemma98_appellMeanValue_Statement P := h
  exact not_lemma98_dirac (h' (P := Pone))

end Kyprianou.Ch09.ParentFalsifier

/-- Platform disproof solution — the parent conjunction contains the false
conjunct `certificate_result_9_8`, so the whole conjunction is false. The
statement is pinned at universe `0`: the checker's target universe
metavariable is then forced to `0` by unification, and the countermodel
lives on `PUnit.{1} : Type 0`. -/
theorem solution :
    ¬ (Kyprianou.Ch09.certificate_result_9_1 ∧
      Kyprianou.Ch09.certificate_result_9_2 ∧
      Kyprianou.Ch09.certificate_result_9_3 ∧
      Kyprianou.Ch09.certificate_result_9_4 ∧
      Kyprianou.Ch09.certificate_result_9_6 ∧
      Kyprianou.Ch09.certificate_result_9_7 ∧
      Kyprianou.Ch09.certificate_result_9_8.{0} ∧
      Kyprianou.Ch09.certificate_result_9_9 ∧
      Kyprianou.Ch09.certificate_result_9_10 ∧
      Kyprianou.Ch09.certificate_result_9_11 ∧
      Kyprianou.Ch09.certificate_result_9_12 ∧
      Kyprianou.Ch09.certificate_result_9_13 ∧
      Kyprianou.Ch09.certificate_result_9_14 ∧
      Kyprianou.Ch09.certificate_result_9_15 ∧
      Kyprianou.Ch09.certificate_exercise_9_1 ∧
      Kyprianou.Ch09.certificate_exercise_9_2) := by
  intro h
  exact Kyprianou.Ch09.ParentFalsifier.not_certificate_result_9_8.{0}
    h.2.2.2.2.2.2.1
