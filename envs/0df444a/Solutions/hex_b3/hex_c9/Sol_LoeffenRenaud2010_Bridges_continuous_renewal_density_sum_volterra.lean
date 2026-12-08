-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.continuous_renewal_density_sum_volterra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:49:31.608177+00:00
-- url     : https://prove2.me/submissions/b57daad6-1a45-4567-80d1-1e58dc15afa9

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

private theorem interval_integral_tsum_of_uniform_bound (a b : ℝ) (hab : a ≤ b)
    (F : ℕ → ℝ → ℝ) (B : ℕ → ℝ) (hB : Summable B)
    (hc : ∀ n, ContinuousOn (F n) (Icc a b))
    (hBound : ∀ n y, y ∈ Icc a b → ‖F n y‖ ≤ B n) :
    (∑' n, ∫ y in a..b, F n y) = ∫ y in a..b, ∑' n, F n y := by
  let I := Icc a b
  have hI : ∀ n, Integrable (F n) (volume.restrict I) :=
    fun n => ((hc n).integrableOn_compact isCompact_Icc).integrable
  have hInt : ∀ n, (∫ y in I, ‖F n y‖) ≤ B n * (b-a) := by
    intro n
    calc
      _ ≤ ∫ _y in I, B n := by
        apply integral_mono_ae (hI n).norm (integrableOn_const (μ := volume) (s := I) isCompact_Icc.measure_ne_top).integrable
        filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Icc] with y hy
        exact hBound n y hy
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab, mul_comm]
  have hS : Summable (fun n => ∫ y in I, ‖F n y‖) :=
    (hB.mul_right (b-a)).of_norm_bounded (fun n => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact hInt n)
  have H := integral_tsum_of_summable_integral_norm hI hS
  simp only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact H

theorem solution (f : ℝ → ℝ) (F : ℕ → ℝ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hf : ContinuousOn f (Ici 0))
    (hfB : ∀ x ≥ (0 : ℝ), 0 ≤ f x ∧ f x ≤ M)
    (hF : ∀ n, ContinuousOn (F n) (Ici 0) ∧
      ∀ x ≥ (0 : ℝ), 0 ≤ F n x ∧ F n x ≤ M * M^n * x^n / (n.factorial : ℝ))
    (h0 : ∀ x ≥ (0 : ℝ), F 0 x = f x)
    (hstep : ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
      F (n+1) x = ∫ y in (0 : ℝ)..x, F n (x-y) * f y) :
    ContinuousOn (fun x => ∑' n, F n x) (Ici 0) ∧
      (∀ x ≥ (0 : ℝ), Summable (fun n => F n x) ∧
        f x ≤ ∑' n, F n x) ∧
      (∀ x ≥ (0 : ℝ), (∑' n, F n x) = f x + ∫ y in (0 : ℝ)..x, (∑' n, F n (x-y)) * f y) := by
  let B (T : ℝ) (n : ℕ) := M * ((M*T)^n / (n.factorial : ℝ))
  have hBs (T : ℝ) : Summable (B T) := (Real.summable_pow_div_factorial (M*T)).mul_left M
  have hBA (T : ℝ) (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 T) : ‖F n x‖ ≤ B T n := by
    rw [Real.norm_of_nonneg ((hF n).2 x hx.1).1]
    refine ((hF n).2 x hx.1).2.trans ?_
    dsimp [B]
    rw [mul_pow, ← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) (by positivity)) (by positivity)
  have hzsum (x : ℝ) (hx : 0 ≤ x) : Summable (fun n => F n x) :=
    (hBs x).of_norm_bounded (fun n => hBA x n x ⟨hx, le_rfl⟩)
  have hzcont (T : ℝ) : ContinuousOn (fun x => ∑' n, F n x) (Icc 0 T) :=
    continuousOn_tsum (fun n => (hF n).1.mono fun _ hy => hy.1) (hBs T) (hBA T)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have H := hzcont (x+1) x (show x ∈ Icc 0 (x+1) from ⟨hx, by linarith⟩)
    have hmem : Icc (0 : ℝ) (x+1) ∈ 𝓝[Ici 0] x := by
      rw [← Ici_inter_Iic]
      exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
    exact H.mono_left (nhdsWithin_le_of_mem hmem)
  · intro x hx
    refine ⟨hzsum x hx, ?_⟩
    rw [(hzsum x hx).tsum_eq_zero_add, h0 x hx]
    exact le_add_of_nonneg_right (tsum_nonneg (fun n => ((hF (n+1)).2 x hx).1))
  · intro x hx
    let G (n : ℕ) (y : ℝ) := F n (x-y) * f y
    have hGcont (n : ℕ) : ContinuousOn (G n) (Icc 0 x) := by
      have hsm : MapsTo (fun y : ℝ => x-y) (Icc 0 x) (Ici 0) :=
        fun y hy => sub_nonneg.mpr hy.2
      have hsc : ContinuousOn (fun y : ℝ => x-y) (Icc 0 x) := by fun_prop
      exact ((hF n).1.comp hsc hsm).mul (hf.mono (fun _ hy => hy.1))
    have hGB (n : ℕ) (y : ℝ) (hy : y ∈ Icc 0 x) : ‖G n y‖ ≤ B x n * M := by
      have hxy : x-y ∈ Icc 0 x := ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩
      rw [show G n y = F n (x-y) * f y from rfl, norm_mul,
        Real.norm_of_nonneg (hfB y hy.1).1]
      exact mul_le_mul (hBA x n (x-y) hxy) (hfB y hy.1).2 (hfB y hy.1).1
        ((norm_nonneg _).trans (hBA x n (x-y) hxy))
    rw [(hzsum x hx).tsum_eq_zero_add, h0 x hx]
    congr 1
    calc
      _ = ∑' n, ∫ y in (0 : ℝ)..x, G n y := tsum_congr (fun n => hstep n x hx)
      _ = ∫ y in (0 : ℝ)..x, ∑' n, G n y :=
        interval_integral_tsum_of_uniform_bound 0 x hx G (fun n => B x n * M)
          ((hBs x).mul_right M) hGcont hGB
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hx] at hy
        exact (hzsum (x-y) (sub_nonneg.mpr hy.2)).tsum_mul_right (f y)
