-- Prove2me | solution 1 for KLP2012.Bridges.exponentialScoreAntitone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:13:53.09638+00:00
-- url     : https://prove2.me/submissions/d048462a-c7a3-4ae8-a8b1-3349eed6a343

import Mathlib
open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (b δ A k : ℝ)
    (hw : IntegrableOn w (Ioo (0:ℝ) b)) (hwn : ∀ y ∈ Ioo (0:ℝ) b, 0 ≤ w y)
    (hδ : 0≤δ) (hk : 0≤k) :
    AntitoneOn (fun t=> δ/t+A-k*(∫ y in Ioo (0:ℝ) b,Real.exp (y*t)*w y)) (Ioi 0) := by
  have hi (t : ℝ) (ht : 0<t) : IntegrableOn (fun y=>Real.exp (y*t)*w y) (Ioo (0:ℝ) b) := by
    apply hw.bdd_mul (by fun_prop) (c:=Real.exp (b*t))
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ:=(volume : Measure ℝ))] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hy.2.le ht.le)
  intro u hu v hv huv
  have hUV : (∫ y in Ioo (0:ℝ) b,Real.exp (y*u)*w y) ≤
      ∫ y in Ioo (0:ℝ) b,Real.exp (y*v)*w y := by
    apply integral_mono_ae (hi u hu) (hi v hv)
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ:=(volume : Measure ℝ))] with y hy
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv hy.1.le)) (hwn y hy)
  exact sub_le_sub
    (add_le_add (div_le_div_of_nonneg_left hδ hu huv) le_rfl)
    (mul_le_mul_of_nonneg_left hUV hk)
