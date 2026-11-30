-- Prove2me | solution 1 for Complex.summable_norm_ascPochhammer_mul_pow_div_factorial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:16.40972+00:00
-- url     : https://prove2.me/submissions/d52f234e-6779-4e94-b321-9c11e5a4b778

module
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Theorems.hex_17.hex_9b.Thm_Complex_ascPochhammer_eval_div_factorial

set_option autoImplicit true
@[expose] public section
open scoped Topology
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution (a t : ℂ) (ht : ‖t‖ < 1) :
    Summable fun n : ℕ =>
      ‖(ascPochhammer ℂ n).eval a / (n.factorial : ℂ) * t ^ n‖ := by
  have hp := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a
  have htball : t ∈ Metric.eball (0 : ℂ) 1 := by
    simp only [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    exact_mod_cast ht
  have hx : t ∈ Metric.eball (0 : ℂ)
      (FormalMultilinearSeries.ofScalars ℂ
        fun n ↦ Ring.choose (a + n - 1) n).radius :=
    (Metric.eball_subset_eball hp.r_le) htball
  have hnorm :=
    (FormalMultilinearSeries.ofScalars ℂ
      fun n ↦ Ring.choose (a + n - 1) n).summable_norm_apply hx
  refine hnorm.congr fun n => ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [← Ring.multichoose_eq, ← ascPochhammer_eval_div_factorial]
end Complex
