-- Prove2me | solution 1 for Kyprianou.Ch05.finiteIntervalUniformIntegralErrorV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:37:20.520184+00:00
-- url     : https://prove2.me/submissions/19bd9e6f-e3c0-4656-bdd3-1a4b19442c30

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Uniform integrand errors vanish when interval masses remain bounded. -/
theorem solution {I : Type} (l : Filter I) (M : I → Measure Real) (a b : Real)
    (F : I → Real → Real) (g : Real → Real) (C : Real)
    (hfin : ∀ᶠ i in l, M i (Ioc a b) < ⊤)
    (hC : ∀ᶠ i in l, (M i (Ioc a b)).toReal ≤ C)
    (hi : ∀ᶠ i in l, IntegrableOn (F i) (Ioc a b) (M i) ∧
      IntegrableOn g (Ioc a b) (M i))
    (hu : ∀ e : Real, 0 < e → ∀ᶠ i in l, ∀ z ∈ Ioc a b, |F i z-g z| ≤ e) :
    Tendsto (fun i => (∫ z in Ioc a b, F i z ∂M i) - ∫ z in Ioc a b, g z ∂M i)
      l (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  have hd : 0 < e/(|C|+1) := div_pos he (by positivity)
  filter_upwards [hfin,hC,hi,hu _ hd] with i hf hc hin huni
  haveI : IsFiniteMeasure ((M i).restrict (Ioc a b)) :=
    ⟨by simpa using hf⟩
  rw [Real.dist_eq,sub_zero,← integral_sub hin.1 hin.2,← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := (M i).restrict (Ioc a b))
    (C := e/(|C|+1)) (f := fun z => F i z-g z) (by
      filter_upwards [ae_restrict_mem (μ := M i) measurableSet_Ioc] with z hz
      simpa only [Real.norm_eq_abs] using huni z hz)
  rw [measureReal_restrict_apply_univ] at h
  apply h.trans_lt
  have hc' : (M i (Ioc a b)).toReal ≤ |C| := hc.trans (le_abs_self C)
  calc
    _ ≤ (e/(|C|+1))*|C| := mul_le_mul_of_nonneg_left hc' hd.le
    _ < e := by
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      nlinarith
