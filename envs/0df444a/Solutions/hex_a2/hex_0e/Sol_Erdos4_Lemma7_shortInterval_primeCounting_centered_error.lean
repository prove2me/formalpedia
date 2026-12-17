-- Prove2me | solution 1 for Erdos4.Lemma7.shortInterval_primeCounting_centered_error
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:40:05.08415+00:00
-- url     : https://prove2.me/submissions/21ba3a2e-dab4-43a5-b087-69283b74dbf3

import Mathlib
import Definitions.hex_af.hex_a4.Def_ArtinSieve
import Theorems.hex_82.hex_1f.Thm_ArtinPrimitiveRoots_siegel_walfisz


set_option autoImplicit false

open scoped BigOperators

namespace Erdos4.Lemma7

open ArtinPrimitiveRoots Real

/-- The modulus-one prime-progression count is the ordinary prime-counting
function.  This is the arithmetic bridge needed when specializing
Siegel--Walfisz to the prime sum in Maynard's Lemma 7. -/
theorem primeCountingAP_one_zero (Y : ℝ) :
    primeCountingAP Y 1 0 = Nat.primeCounting ⌊Y⌋₊ := by
  simp [primeCountingAP, Nat.primeCounting, Nat.primeCounting',
    Nat.count_eq_card_filter_range, Nat.ModEq, Nat.mod_one]

/-- Modulus-one Siegel--Walfisz, with an arbitrary fixed logarithmic saving.
The lower limit `exp 1` is only a convenient eventual domain: it makes the
modulus condition at `q = 1` immediate. -/
theorem exists_primeCounting_logIntegral_error (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ Y : ℝ, Real.exp 1 ≤ Y →
      |(Nat.primeCounting ⌊Y⌋₊ : ℝ) - logIntegral Y| ≤
        C * (Y * Real.log Y ^ (-A)) := by
  obtain ⟨C, hC⟩ := ArtinPrimitiveRoots.siegel_walfisz A 1 hA zero_lt_one
  refine ⟨C, fun Y hY => ?_⟩
  have hlog : 1 ≤ Real.log Y := by
    have hYpos : 0 < Y := (Real.exp_pos 1).trans_le hY
    simpa using Real.log_le_log (Real.exp_pos 1) hY
  have htwo : (2 : ℝ) ≤ Y := by
    have hexp : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.exp_one_gt_d9]
    exact le_of_lt (hexp.trans_le hY)
  have h := hC Y htwo 1 le_rfl (by simpa using hlog) 0 (by simp)
  simpa [primeCountingAP_one_zero] using h

/-- Unconditional short-interval prime-counting error with arbitrary fixed
logarithmic saving.  The two endpoints may move, subject to `X ≤ Y ≤ 2X`.
Subtracting the modulus-one Siegel--Walfisz estimates at `X` and `Y` controls
the prime count between those endpoints by the difference of logarithmic
integrals, up to `O_A(X (log X)^(-A))`.

This is the endpoint-error interface needed for the short-interval prime
count in Maynard's Lemma 7.  It deliberately leaves the separate elementary
estimate `Li(Y)-Li(X) ~ (Y-X)/log X` to the next component. -/
theorem exists_shortInterval_primeCounting_logIntegral_error
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ, Real.exp 1 ≤ X → X ≤ Y → Y ≤ 2 * X →
      |((Nat.primeCounting ⌊Y⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊) -
        (logIntegral Y - logIntegral X)| ≤ C * (X * Real.log X ^ (-A)) := by
  obtain ⟨C, hC⟩ := exists_primeCounting_logIntegral_error A hA
  refine ⟨3 * |C|, mul_nonneg (by norm_num) (abs_nonneg C), fun X Y hX hXY hYX => ?_⟩
  have hY : Real.exp 1 ≤ Y := hX.trans hXY
  have hXe := hC X hX
  have hYe := hC Y hY
  have hXpos : 0 < X := (Real.exp_pos 1).trans_le hX
  have hlogX : 0 < Real.log X := by
    apply Real.log_pos
    have := Real.exp_one_gt_d9.trans_le hX
    norm_num at this ⊢
    linarith
  have hlogXY : Real.log X ≤ Real.log Y := Real.log_le_log hXpos hXY
  have hrpow : Real.log Y ^ (-A) ≤ Real.log X ^ (-A) :=
    Real.rpow_le_rpow_of_nonpos hlogX hlogXY (neg_nonpos.mpr hA.le)
  have hpowX : 0 ≤ Real.log X ^ (-A) := Real.rpow_nonneg hlogX.le _
  have hpowY : 0 ≤ Real.log Y ^ (-A) := Real.rpow_nonneg (hlogX.trans_le hlogXY).le _
  have hYpos : 0 < Y := hXpos.trans_le hXY
  have hfirst : |C| * (Y * Real.log Y ^ (-A)) ≤
      2 * |C| * (X * Real.log X ^ (-A)) := by
    calc
      |C| * (Y * Real.log Y ^ (-A)) ≤ |C| * (Y * Real.log X ^ (-A)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrpow hYpos.le) (abs_nonneg C)
      _ ≤ |C| * ((2 * X) * Real.log X ^ (-A)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hYX hpowX) (abs_nonneg C)
      _ = 2 * |C| * (X * Real.log X ^ (-A)) := by ring
  calc
    |((Nat.primeCounting ⌊Y⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊) -
        (logIntegral Y - logIntegral X)| =
        |((Nat.primeCounting ⌊Y⌋₊ : ℝ) - logIntegral Y) -
          ((Nat.primeCounting ⌊X⌋₊ : ℝ) - logIntegral X)| := by ring_nf
    _ ≤ |(Nat.primeCounting ⌊Y⌋₊ : ℝ) - logIntegral Y| +
          |(Nat.primeCounting ⌊X⌋₊ : ℝ) - logIntegral X| := abs_sub _ _
    _ ≤ C * (Y * Real.log Y ^ (-A)) + C * (X * Real.log X ^ (-A)) :=
      add_le_add hYe hXe
    _ ≤ |C| * (Y * Real.log Y ^ (-A)) + |C| * (X * Real.log X ^ (-A)) :=
      add_le_add
        (mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg hYpos.le hpowY))
        (mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg hXpos.le hpowX))
    _ ≤ 2 * |C| * (X * Real.log X ^ (-A)) +
          |C| * (X * Real.log X ^ (-A)) := add_le_add hfirst le_rfl
    _ = 3 * |C| * (X * Real.log X ^ (-A)) := by ring

/-- Integrability of `1 / log` on a compact interval away from `1`. -/
theorem intervalIntegrable_one_div_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume a b := by
  have hpos : ∀ t ∈ Set.uIcc a b, 0 < t := by
    intro t ht
    exact zero_lt_one.trans ((lt_min ha hb).trans_le ht.1)
  have hone : ∀ t ∈ Set.uIcc a b, 1 < t := by
    intro t ht
    exact (lt_min ha hb).trans_le ht.1
  have hlogcont : ContinuousOn Real.log (Set.uIcc a b) :=
    Real.continuousOn_log.mono (fun t ht => by
      change t ≠ 0
      exact (hpos t ht).ne')
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.div hlogcont (fun t ht =>
    ne_of_gt (Real.log_pos (hone t ht)))

/-- Exact interval-integral formula for a difference of logarithmic integrals. -/
theorem logIntegral_sub_logIntegral {X Y : ℝ} (hX : 1 < X) (hY : 1 < Y) :
    logIntegral Y - logIntegral X = ∫ t in X..Y, 1 / Real.log t := by
  simpa only [logIntegral] using
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_one_div_log (a := (2 : ℝ)) (b := Y) (by norm_num) hY)
      (intervalIntegrable_one_div_log (a := (2 : ℝ)) (b := X) (by norm_num) hX)

/-- The lower logarithmic-integral main-term bound. -/
theorem div_log_right_le_logIntegral_sub {X Y : ℝ}
    (hX : 1 < X) (hXY : X ≤ Y) :
    (Y - X) / Real.log Y ≤ logIntegral Y - logIntegral X := by
  have hY : 1 < Y := hX.trans_le hXY
  have hint := intervalIntegrable_one_div_log hX hY
  rw [logIntegral_sub_logIntegral hX hY]
  calc
    (Y - X) / Real.log Y = ∫ _t in X..Y, (1 / Real.log Y : ℝ) := by
      simp [div_eq_mul_inv]
    _ ≤ ∫ t in X..Y, 1 / Real.log t := by
      apply intervalIntegral.integral_mono_on hXY intervalIntegrable_const hint
      intro t ht
      apply one_div_le_one_div_of_le (Real.log_pos (hX.trans_le ht.1))
      exact Real.log_le_log (zero_lt_one.trans (hX.trans_le ht.1)) ht.2
    _ = ∫ t in X..Y, 1 / Real.log t := rfl

/-- The upper logarithmic-integral main-term bound. -/
theorem logIntegral_sub_le_div_log_left {X Y : ℝ}
    (hX : 1 < X) (hXY : X ≤ Y) :
    logIntegral Y - logIntegral X ≤ (Y - X) / Real.log X := by
  have hY : 1 < Y := hX.trans_le hXY
  have hint := intervalIntegrable_one_div_log hX hY
  rw [logIntegral_sub_logIntegral hX hY]
  calc
    (∫ t in X..Y, 1 / Real.log t) ≤ ∫ _t in X..Y, (1 / Real.log X : ℝ) := by
      apply intervalIntegral.integral_mono_on hXY hint intervalIntegrable_const
      intro t ht
      apply one_div_le_one_div_of_le (Real.log_pos hX)
      exact Real.log_le_log (zero_lt_one.trans hX) ht.1
    _ = (Y - X) / Real.log X := by simp [div_eq_mul_inv]

/-- Complete two-sided short-interval prime-count estimate.  Except for the
explicit `O_A` remainder, the lower and upper main terms differ only by which
endpoint's logarithm is used. -/
theorem exists_shortInterval_primeCounting_bounds (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ, Real.exp 1 ≤ X → X ≤ Y → Y ≤ 2 * X →
      (Y - X) / Real.log Y - C * (X * Real.log X ^ (-A)) ≤
          (Nat.primeCounting ⌊Y⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊ ∧
        (Nat.primeCounting ⌊Y⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊ ≤
          (Y - X) / Real.log X + C * (X * Real.log X ^ (-A)) := by
  obtain ⟨C, hC0, hC⟩ := exists_shortInterval_primeCounting_logIntegral_error A hA
  refine ⟨C, hC0, fun X Y hX hXY hYX => ?_⟩
  have h1X : 1 < X := by
    have h := Real.exp_one_gt_d9.trans_le hX
    norm_num at h ⊢
    linarith
  have hlow := div_log_right_le_logIntegral_sub h1X hXY
  have hupp := logIntegral_sub_le_div_log_left h1X hXY
  have herr := abs_le.mp (hC X Y hX hXY hYX)
  constructor <;> linarith

/-- The centered logarithmic-integral approximation retains a factor of the
interval length.  This matters for intervals as short as `X / log X ^ 2`. -/
theorem abs_logIntegral_sub_centered_le {X Y : ℝ}
    (hX : Real.exp 1 ≤ X) (hXY : X ≤ Y) (hYX : Y ≤ 2 * X) :
    |(logIntegral Y - logIntegral X) - (Y - X) / Real.log X| ≤
      (Y - X) * Real.log 2 / (Real.log X) ^ 2 := by
  have h1X : 1 < X := by
    have h := Real.exp_one_gt_d9.trans_le hX
    norm_num at h ⊢
    linarith
  have hXpos : 0 < X := zero_lt_one.trans h1X
  have hY : 1 < Y := h1X.trans_le hXY
  have ha : 0 < Real.log X := Real.log_pos h1X
  have hb : 0 < Real.log Y := Real.log_pos hY
  have hab : Real.log X ≤ Real.log Y := Real.log_le_log hXpos hXY
  have hL : 0 ≤ Y - X := sub_nonneg.mpr hXY
  have hdelta : 0 ≤ Real.log Y - Real.log X := sub_nonneg.mpr hab
  have hlogtwo : Real.log Y - Real.log X ≤ Real.log 2 := by
    have h := Real.log_le_log (hXpos.trans_le hXY) hYX
    rw [Real.log_mul (by norm_num) hXpos.ne'] at h
    linarith
  have hlow := div_log_right_le_logIntegral_sub h1X hXY
  have hupp := logIntegral_sub_le_div_log_left h1X hXY
  have hid : 1 / Real.log X - 1 / Real.log Y =
      (Real.log Y - Real.log X) / (Real.log X * Real.log Y) := by
    field_simp [ha.ne', hb.ne']
  have hfrac : (Real.log Y - Real.log X) / (Real.log X * Real.log Y) ≤
      (Real.log Y - Real.log X) / (Real.log X) ^ 2 := by
    apply (div_le_div_iff₀ (mul_pos ha hb) (sq_pos_of_pos ha)).2
    nlinarith [mul_nonneg (mul_nonneg hdelta ha.le) hdelta]
  have hfrac2 : (Real.log Y - Real.log X) / (Real.log X) ^ 2 ≤
      Real.log 2 / (Real.log X) ^ 2 :=
    (div_le_div_iff_of_pos_right (sq_pos_of_pos ha)).2 hlogtwo
  calc
    |(logIntegral Y - logIntegral X) - (Y - X) / Real.log X| =
        (Y - X) / Real.log X - (logIntegral Y - logIntegral X) :=
      by rw [abs_of_nonpos (sub_nonpos.mpr hupp)]; ring
    _ ≤ (Y - X) / Real.log X - (Y - X) / Real.log Y := by linarith
    _ = (Y - X) * (1 / Real.log X - 1 / Real.log Y) := by ring
    _ = (Y - X) *
        ((Real.log Y - Real.log X) / (Real.log X * Real.log Y)) := by rw [hid]
    _ ≤ (Y - X) * ((Real.log Y - Real.log X) / (Real.log X) ^ 2) :=
      mul_le_mul_of_nonneg_left hfrac hL
    _ ≤ (Y - X) * (Real.log 2 / (Real.log X) ^ 2) :=
      mul_le_mul_of_nonneg_left hfrac2 hL
    _ = (Y - X) * Real.log 2 / (Real.log X) ^ 2 := by ring

/-- Moving-endpoint short-interval PNT with arbitrary logarithmic saving and
an explicit centered main term.  Both remainder terms are uniform for
`exp 1 ≤ X ≤ Y ≤ 2X`; no qualitative PNT hypothesis is used. -/
theorem exists_shortInterval_primeCounting_centered_error (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ, Real.exp 1 ≤ X → X ≤ Y → Y ≤ 2 * X →
      |((Nat.primeCounting ⌊Y⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊) -
        (Y - X) / Real.log X| ≤
          C * (X * Real.log X ^ (-A)) +
            (Y - X) * Real.log 2 / (Real.log X) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_shortInterval_primeCounting_logIntegral_error A hA
  refine ⟨C, hC0, fun X Y hX hXY hYX => ?_⟩
  have herr := hC X Y hX hXY hYX
  have hli := abs_logIntegral_sub_centered_le hX hXY hYX
  have htri :
      |((Nat.primeCounting ⌊Y⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊) -
        (Y - X) / Real.log X| ≤
      |((Nat.primeCounting ⌊Y⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊) -
        (logIntegral Y - logIntegral X)| +
      |(logIntegral Y - logIntegral X) - (Y - X) / Real.log X| := by
    have heq :
        ((Nat.primeCounting ⌊Y⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊) -
          (Y - X) / Real.log X =
        (((Nat.primeCounting ⌊Y⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊) -
          (logIntegral Y - logIntegral X)) +
        ((logIntegral Y - logIntegral X) - (Y - X) / Real.log X) := by ring
    rw [heq]
    exact abs_add_le _ _
  exact htri.trans (add_le_add herr hli)

end Erdos4.Lemma7

#print axioms Erdos4.Lemma7.primeCountingAP_one_zero
#print axioms Erdos4.Lemma7.exists_primeCounting_logIntegral_error
#print axioms Erdos4.Lemma7.exists_shortInterval_primeCounting_logIntegral_error
#print axioms Erdos4.Lemma7.intervalIntegrable_one_div_log
#print axioms Erdos4.Lemma7.logIntegral_sub_logIntegral
#print axioms Erdos4.Lemma7.div_log_right_le_logIntegral_sub
#print axioms Erdos4.Lemma7.logIntegral_sub_le_div_log_left
#print axioms Erdos4.Lemma7.exists_shortInterval_primeCounting_bounds
#print axioms Erdos4.Lemma7.abs_logIntegral_sub_centered_le
#print axioms Erdos4.Lemma7.exists_shortInterval_primeCounting_centered_error


set_option autoImplicit false

open ArtinPrimitiveRoots Real

/-- Direct candidate for the proposed reusable Lemma 7 short-interval PNT
component.  The only platform dependency is the already Proved, unconditional
`ArtinPrimitiveRoots.siegel_walfisz`. -/
theorem solution (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ, Real.exp 1 ≤ X → X ≤ Y → Y ≤ 2 * X →
      |((Nat.primeCounting ⌊Y⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊) -
        (Y - X) / Real.log X| ≤
          C * (X * Real.log X ^ (-A)) +
            (Y - X) * Real.log 2 / (Real.log X) ^ 2 :=
  Erdos4.Lemma7.exists_shortInterval_primeCounting_centered_error A hA

#print axioms solution
