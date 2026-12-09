-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.discountTerminalIncrementLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:08:06.467355+00:00
-- url     : https://prove2.me/submissions/6637c336-02ea-4b5c-b72c-505be216b4a1

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in
theorem solution (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (X D B b f : ℝ → ℝ) (hmX : Measurable X) (hD : Monotone D)
    (hX : ∀ s > 0, ContinuousWithinAt X (Ici s) s)
    (K : ℝ≥0) (hmB : Measurable B) (hB : LipschitzOnWith K B (Ici 0))
    (hd : ∀ᵐ s ∂volume, 0 < s → HasDerivAt B (b s) s)
    (x T M : ℝ) (hM : 0 ≤ M) (hf : Continuous f) (hfb : ∀ y, ‖f y‖ ≤ M)
    (S : Set ℝ) (hmS : MeasurableSet S) :
    let U (s : ℝ) := x+X s-D s
    Tendsto (fun n => ∫ s in Ioo (0:ℝ) T, S.indicator
      (fun s => ((B (s+h n)-B s)/h n)*f (U (s+h n))) s) atTop
      (𝓝 (∫ s in Ioo (0:ℝ) T, S.indicator (fun s => b s*f (U s)) s)) := by
  classical
  dsimp only
  let U (s : ℝ) := x+X s-D s
  let V := (volume : Measure ℝ).restrict (Ioo (0:ℝ) T)
  letI : IsFiniteMeasure V := ⟨by
    change ((volume : Measure ℝ).restrict (Ioo 0 T)) univ < ⊤
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let d (n : ℕ) (s : ℝ) := ((B (s+h n)-B s)/h n)*f (U (s+h n))
  let C := (K:ℝ)*M
  have hmU : Measurable U := (measurable_const.add hmX).sub hD.measurable
  have hmd (n : ℕ) : AEStronglyMeasurable (S.indicator (d n)) V := by
    have hadd : Measurable (fun s => s+h n) := measurable_id.add_const _
    exact (((((hmB.comp hadd).sub hmB).div_const _).mul
      (hf.measurable.comp (hmU.comp hadd))).indicator hmS).aestronglyMeasurable
  have Cb (n : ℕ) : ∀ᵐ s ∂V, ‖S.indicator (d n) s‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    by_cases hsS : s ∈ S
    · rw [indicator_of_mem hsS]
      have hB' := (lipschitzOnWith_iff_dist_le_mul.mp hB) (s+h n) (show s+h n ∈ Ici (0:ℝ) from add_nonneg hs.1.le (hh n).le)
        s (show s ∈ Ici (0:ℝ) from hs.1.le)
      rw [Real.dist_eq,Real.dist_eq,add_sub_cancel_left,abs_of_pos (hh n)] at hB'
      have hn : ‖(B (s+h n)-B s)/h n‖ ≤ (K:ℝ) := by
        rw [Real.norm_eq_abs,abs_div,abs_of_pos (hh n)]
        exact (div_le_iff₀ (hh n)).2 (by simpa only [mul_comm] using hB')
      rw [show d n s = ((B (s+h n)-B s)/h n)*f (U (s+h n)) from rfl,norm_mul]
      exact mul_le_mul hn (hfb _) (norm_nonneg _) K.coe_nonneg
    · rw [indicator_of_notMem hsS]
      simpa only [Real.norm_eq_abs,abs_zero] using mul_nonneg K.coe_nonneg hM
  apply tendsto_integral_of_dominated_convergence (μ := V) (fun _ => C) hmd
    (integrable_const _) Cb
  have hCD : ∀ᵐ s : ℝ ∂volume, ContinuousAt D s := by
    filter_upwards [hD.countable_not_continuousAt.ae_notMem volume] with s hs
    exact not_not.mp hs
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_of_ae hCD,
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs hDs hst
  by_cases hS : s ∈ S
  · have Hh : Tendsto h atTop (𝓝[>] (0:ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hh⟩
    have H := ((hs hst.1).tendsto_slope_zero_right.comp Hh)
    have hsh : Tendsto (fun n => s+h n) atTop (𝓝[Ici s] s) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨?_,Eventually.of_forall (fun n => le_add_of_nonneg_right (hh n).le)⟩
      simpa using hlim.const_add s
    have hXs := (hX s hst.1).tendsto.comp hsh
    have hD' := hDs.tendsto.comp (tendsto_nhdsWithin_iff.1 hsh).1
    have hUs : Tendsto (fun n => U (s+h n)) atTop (𝓝 (U s)) :=
      (hXs.const_add x).sub hD'
    have hHs := H.mul (hf.continuousAt.tendsto.comp hUs)
    simpa only [indicator_of_mem hS,d,U,div_eq_inv_mul,smul_eq_mul,Function.comp_def] using hHs
  · simp only [indicator_of_notMem hS]
    exact tendsto_const_nhds
