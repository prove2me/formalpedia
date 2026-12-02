-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.centralLogGenerating_eq_closedForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:13:27.231744+00:00
-- url     : https://prove2.me/submissions/1fca8462-b36d-4539-a949-0184c87e8c6f

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Theorems.hex_84.hex_c3.Thm_SquareMaximality_ClosedWalk_hasSum_centralBinom_mul_pow
import Theorems.hex_15.hex_e3.Thm_SquareMaximality_ClosedWalk_hasDerivAt_centralLogGenerating
section
namespace SquareMaximality
namespace ClosedWalk
open Filter Finset
open scoped Topology
private lemma hasSum_centralRatio_mul_pow {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ centralRatio n * t ^ n)
      (1 / Real.sqrt (1 - t)) := by
  have harg : |4 * (t / 4)| < 1 := by
    have hfour : (4 : ℝ) * (t / 4) = t := by ring
    rwa [hfour]
  have h := hasSum_centralBinom_mul_pow harg
  have heq : (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * (t / 4) ^ n) =
      (fun n : ℕ ↦ centralRatio n * t ^ n) := by
    funext n
    dsimp [centralRatio]
    rw [div_pow]
    ring
  rw [heq] at h
  have h' : HasSum (fun n : ℕ ↦ centralRatio n * t ^ n)
      (1 / Real.sqrt (1 - 4 * (t / 4))) := h
  convert h' using 1
  congr 2
  ring
private lemma hasSum_centralRatio_succ_mul_pow {t : ℝ} (ht : |t| < 1)
    (ht0 : t ≠ 0) :
    HasSum (fun n : ℕ ↦ centralRatio (n + 1) * t ^ n)
      ((1 / Real.sqrt (1 - t) - 1) / t) := by
  let f : ℕ → ℝ := fun n ↦ centralRatio n * t ^ n
  have htail : HasSum (fun n : ℕ ↦ f (n + 1))
      (1 / Real.sqrt (1 - t) - 1) := by
    have h := (hasSum_nat_add_iff' 1).2 (hasSum_centralRatio_mul_pow ht)
    simpa [f, centralRatio, Nat.centralBinom_zero] using h
  have hscaled := htail.mul_left t⁻¹
  have heq : (fun n : ℕ ↦ t⁻¹ * f (n + 1)) =
      (fun n : ℕ ↦ centralRatio (n + 1) * t ^ n) := by
    funext n
    dsimp [f]
    rw [pow_succ]
    field_simp
  rw [heq] at hscaled
  have hscaled' : HasSum (fun n : ℕ ↦ centralRatio (n + 1) * t ^ n)
      (t⁻¹ * (1 / Real.sqrt (1 - t) - 1)) := hscaled
  convert hscaled' using 1
  rw [div_eq_mul_inv]
  ring
private lemma hasDerivAt_centralLogClosedForm {t : ℝ} (ht : |t| < 1) :
    HasDerivAt centralLogClosedForm
      (1 / (Real.sqrt (1 - t) * (1 + Real.sqrt (1 - t)))) t := by
  have hbase : 0 < 1 - t := by
    rw [abs_lt] at ht
    linarith
  have hsqrt : HasDerivAt (fun z : ℝ ↦ Real.sqrt (1 - z))
      (-1 / (2 * Real.sqrt (1 - t))) t := by
    simpa only [Pi.sub_apply, Function.const_apply, id_eq, zero_sub] using
      (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).sqrt hbase.ne')
  have harg : HasDerivAt (fun z : ℝ ↦ (1 + Real.sqrt (1 - z)) / 2)
      ((-1 / (2 * Real.sqrt (1 - t))) / 2) t := by
    simpa only [Pi.add_apply, Function.const_apply, zero_add] using
      ((hasDerivAt_const t 1).add hsqrt).div_const 2
  have harg_ne : (1 + Real.sqrt (1 - t)) / 2 ≠ 0 := by positivity
  have hlog := harg.log harg_ne
  change HasDerivAt (fun z : ℝ ↦ -2 * Real.log ((1 + Real.sqrt (1 - z)) / 2)) _ t
  apply (hlog.const_mul (-2)).congr_deriv
  field_simp [Real.sqrt_ne_zero'.mpr hbase]
private lemma tsum_centralRatio_succ_mul_pow {t : ℝ} (ht : |t| < 1) :
    (∑' n : ℕ, centralRatio (n + 1) * t ^ n) =
      1 / (Real.sqrt (1 - t) * (1 + Real.sqrt (1 - t))) := by
  have hbase : 0 ≤ 1 - t := by
    rw [abs_lt] at ht
    linarith
  by_cases ht0 : t = 0
  · subst t
    rw [tsum_eq_single 0]
    · norm_num [centralRatio, Nat.centralBinom]
    · intro n hn
      simp [hn]
  · rw [(hasSum_centralRatio_succ_mul_pow ht ht0).tsum_eq]
    have hsqrt_ne : Real.sqrt (1 - t) ≠ 0 := by
      apply Real.sqrt_ne_zero'.mpr
      rw [abs_lt] at ht
      linarith
    have hsquare : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt hbase
    field_simp
    nlinarith
end ClosedWalk
end SquareMaximality
end

set_option autoImplicit true
open SquareMaximality
open SquareMaximality.ClosedWalk
open Filter Finset
open scoped Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {t : ℝ} (ht : |t| < 1) :
    centralLogGenerating t = centralLogClosedForm t := by
  have hdiffSeries : DifferentiableOn ℝ centralLogGenerating (Set.Ioo (-1) 1) :=
    fun z hz ↦ (hasDerivAt_centralLogGenerating (abs_lt.2 hz)).differentiableAt.differentiableWithinAt
  have hdiffClosed : DifferentiableOn ℝ centralLogClosedForm (Set.Ioo (-1) 1) :=
    fun z hz ↦ (hasDerivAt_centralLogClosedForm (abs_lt.2 hz)).differentiableAt.differentiableWithinAt
  have hderiv : Set.EqOn (deriv centralLogGenerating) (deriv centralLogClosedForm)
      (Set.Ioo (-1) 1) := by
    intro z hz
    rw [(hasDerivAt_centralLogGenerating (abs_lt.2 hz)).deriv,
      (hasDerivAt_centralLogClosedForm (abs_lt.2 hz)).deriv,
      tsum_centralRatio_succ_mul_pow (abs_lt.2 hz)]
  have heq := isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (-1 : ℝ) 1).isPreconnected
    hdiffSeries hdiffClosed hderiv (show (0 : ℝ) ∈ Set.Ioo (-1) 1 by norm_num)
    (by norm_num [centralLogGenerating, centralLogClosedForm])
  exact heq (abs_lt.1 ht)
end SquareMaximality.ClosedWalk
