-- Prove2me | solution 1 for Kyprianou.Ch06.logarithmicWeightedCharacterRoots
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:27:43.940749+00:00
-- url     : https://prove2.me/submissions/950a6851-b906-4861-ae17-b0057bc5fe70

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Theorems.hex_ed.hex_7a.Thm_Kyprianou_Ch06_finiteIntensityCompoundPoissonCharacterLaw
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

/-- Logarithmically weighted probability laws yield all convolution roots. -/
theorem solution {E : Type} [MeasurableSpace E] [AddCommMonoid E]
    [MeasurableAdd₂ E] (q : Real) (hq : 0 ≤ q) (hq1 : q < 1)
    (mu : Nat → Measure E) (hm : ∀ n, IsProbabilityMeasure (mu n))
    (m : Nat) (hm0 : 0 < m) :
    ∃ nu : Measure E, IsProbabilityMeasure nu ∧
      ∀ f : E → Complex, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
        f 0 = 1 → (∀ x y, f (x+y) = f x * f y) →
        (∫ x, f x ∂nu)^m =
          Complex.exp (-(∑' n : Nat, ((q^(n+1)/(n+1 : Real) : Real) : Complex) *
            (1-∫ x, f x ∂mu n))) := by
  let w (n : Nat) : Real := q^(n+1)/(n+1 : Real)
  have hw (n : Nat) : 0 ≤ w n := by dsimp [w]; positivity
  have hs : Summable w := by
    apply Summable.of_nonneg_of_le hw _ (summable_geometric_of_lt_one hq hq1)
    intro n
    dsimp [w]
    rw [pow_succ]
    apply (div_le_iff₀ (by positivity : 0 < (n : Real)+1)).mpr
    have hn : 0 ≤ q^n := pow_nonneg hq _
    nlinarith [mul_nonneg hn (Nat.cast_nonneg (α := Real) n)]
  let L := Measure.sum fun n => ENNReal.ofReal (w n) • mu n
  have hL : IsFiniteMeasure L := by
    constructor
    change (Measure.sum _) Set.univ < ⊤
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply,smul_eq_mul]
    have he (n : Nat) : mu n Set.univ = 1 := (hm n).measure_univ
    simp_rw [he,mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw hs]
    exact ENNReal.ofReal_lt_top
  let _ : IsFiniteMeasure L := hL
  let K := ENNReal.ofReal (1/(m : Real)) • L
  let _ : IsFiniteMeasure K := ⟨by dsimp [K]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top L _)⟩
  obtain ⟨nu,hnu,hchar⟩ := Kyprianou.Ch06.finiteIntensityCompoundPoissonCharacterLaw K
  refine ⟨nu,hnu,?_⟩
  intro f hf hb h0 hadd
  rw [hchar f hf hb h0 hadd, ← Complex.exp_nat_mul]
  have hi : Integrable (fun x => f x-1) L :=
    (integrable_const (2 : Real)).mono' (hf.sub measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        calc ‖f x-1‖ ≤ ‖f x‖ + ‖(1 : Complex)‖ := norm_sub_le _ _
             _ ≤ 2 := by norm_num; linarith [hb x])
  have hsum : (∫ x, f x-1 ∂L) =
      ∑' n : Nat, (w n : Complex)*(∫ x, f x ∂mu n - 1) := by
    change (∫ x, f x-1 ∂Measure.sum _) = _
    rw [integral_sum_measure hi]
    apply tsum_congr
    intro n
    let _ : IsProbabilityMeasure (mu n) := hm n
    have hif : Integrable f (mu n) := (integrable_const (1 : Real)).mono'
      hf.aestronglyMeasurable (Eventually.of_forall hb)
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hw n),integral_sub hif (integrable_const _)]
    simp [Complex.real_smul]
  congr 1
  change (m : Complex) * (∫ x, f x-1 ∂K) = _
  rw [show (∫ x, f x-1 ∂K) = (1/(m : Real)) • (∫ x, f x-1 ∂L) by
    dsimp [K]; simp only [integral_smul_measure,ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(m : Real)),Complex.real_smul]]
  simp only [Complex.real_smul]
  have hmne : (m : Complex) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm0)
  push_cast
  rw [show (m : Complex) * (1/(m : Complex) * (∫ x, f x-1 ∂L)) =
    (∫ x, f x-1 ∂L) by field_simp]
  rw [hsum, ← tsum_neg]
  apply tsum_congr
  intro n
  dsimp [w]
  push_cast
  ring
