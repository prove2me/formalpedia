-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertIntegratedMarkExponentialChords
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:53:21.138571+00:00
-- url     : https://prove2.me/submissions/47543fd1-9f98-49f9-8e48-e85ad92e23fc

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Theorems.hex_3f.hex_13.Thm_Kyprianou_Ch06_WorkerA_bertCappedExponentialChords
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

/-- Integrated exponential chord inequalities for a positive mark distribution. -/
theorem solution (F : Measure Real) [IsProbabilityMeasure F]
    (hF : ∀ᵐ u ∂F, 0 ≤ u) (x : Real) (hx : 0 < x) :
    let A := (∫⁻ u, ENNReal.ofReal (min x u) ∂F).toReal
    let M := (∫⁻ u, ENNReal.ofReal (Real.exp (min x u/x)) ∂F).toReal
    let L := (∫⁻ u, ENNReal.ofReal (Real.exp (-u/x)) ∂F).toReal
    M - 1 ≤ (Real.exp 1 - 1) * A / x ∧
      (1-Real.exp (-1)) * A / x ≤ 1 - L := by
  let a (u : Real) := min x u
  let m (u : Real) := Real.exp (min x u/x)
  let l (u : Real) := Real.exp (-u/x)
  have ha : Integrable a F := by
    apply Integrable.of_bound (C := x)
    · exact (by dsimp [a]; fun_prop : Measurable a).aestronglyMeasurable
    · filter_upwards [hF] with u hu
      change ‖min x u‖ ≤ x
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min hx.le hu)]
      exact min_le_left _ _
  have hm : Integrable m F := by
    apply Integrable.of_bound (C := Real.exp 1)
    · exact (by dsimp [m]; fun_prop : Measurable m).aestronglyMeasurable
    · filter_upwards with u
      change ‖Real.exp (min x u/x)‖ ≤ Real.exp 1
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((div_le_iff₀ hx).2 (by simpa using min_le_left x u))
  have hl : Integrable l F := by
    apply Integrable.of_bound (C := 1)
    · exact (by dsimp [l]; fun_prop : Measurable l).aestronglyMeasurable
    · filter_upwards [hF] with u hu
      change ‖Real.exp (-u/x)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hx.le)
  have hAr : (∫⁻ u, ENNReal.ofReal (a u) ∂F).toReal = ∫ u, a u ∂F := by
    rw [← ofReal_integral_eq_lintegral_ofReal ha (hF.mono fun u hu => le_min hx.le hu)]
    exact ENNReal.toReal_ofReal (integral_nonneg_of_ae (hF.mono fun u hu => le_min hx.le hu))
  have hMr : (∫⁻ u, ENNReal.ofReal (m u) ∂F).toReal = ∫ u, m u ∂F := by
    rw [← ofReal_integral_eq_lintegral_ofReal hm (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hLr : (∫⁻ u, ENNReal.ofReal (l u) ∂F).toReal = ∫ u, l u ∂F := by
    rw [← ofReal_integral_eq_lintegral_ofReal hl (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hcap (u : Real) : min 1 (u/x) = a u / x := by
    dsimp [a]
    rcases le_total u x with h|h
    · rw [min_eq_right ((div_le_iff₀ hx).2 (by simpa using h)),min_eq_right h]
    · rw [min_eq_left ((le_div_iff₀ hx).2 (by simpa using h)),min_eq_left h,div_self (ne_of_gt hx)]
  have hpos : ∀ᵐ u ∂F, m u - 1 ≤ (Real.exp 1 - 1) / x * a u := by
    filter_upwards [hF] with u hu
    have h := (Kyprianou.Ch06.WorkerA.bertCappedExponentialChords (u/x) (div_nonneg hu hx.le)).1
    rw [hcap] at h
    change Real.exp (a u/x)-1 ≤ _
    convert h using 1 <;> ring
  have hneg : ∀ᵐ u ∂F, (1-Real.exp (-1))/x * a u ≤ 1-l u := by
    filter_upwards [hF] with u hu
    have h := (Kyprianou.Ch06.WorkerA.bertCappedExponentialChords (u/x) (div_nonneg hu hx.le)).2
    rw [hcap] at h
    change _ ≤ 1-Real.exp (-u/x)
    convert h using 1 <;> ring
  have hp := integral_mono_ae (hm.sub (integrable_const 1)) (ha.const_mul _) hpos
  have hn := integral_mono_ae (ha.const_mul _) ((integrable_const 1).sub hl) hneg
  change (∫ u, m u-1 ∂F) ≤ ∫ u, (Real.exp 1-1)/x*a u ∂F at hp
  change (∫ u, (1-Real.exp (-1))/x*a u ∂F) ≤ ∫ u, 1-l u ∂F at hn
  rw [integral_sub hm (integrable_const 1),integral_const,integral_const_mul] at hp
  rw [integral_sub (integrable_const 1) hl,integral_const,integral_const_mul] at hn
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hp hn
  change (∫⁻ u, ENNReal.ofReal (m u) ∂F).toReal-1 ≤
    (Real.exp 1-1)*(∫⁻ u, ENNReal.ofReal (a u) ∂F).toReal/x ∧
    (1-Real.exp (-1))*(∫⁻ u, ENNReal.ofReal (a u) ∂F).toReal/x ≤
      1-(∫⁻ u, ENNReal.ofReal (l u) ∂F).toReal
  rw [hAr,hMr,hLr]
  constructor
  · convert hp using 1 <;> ring
  · convert hn using 1 <;> ring
