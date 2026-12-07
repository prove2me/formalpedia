-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.immigration_laplace_continuous_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:18:34.986418+00:00
-- url     : https://prove2.me/submissions/5253ac77-81c8-434f-9e80-3aa91d321a69

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_1f.hex_96.Thm_Kyprianou_Ch10_Grey_immigration_cumulant_continuous_at_zero
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (I : Immigration.Parameters) (u : Time → Time → Time) (hU : ∀ s θ, u s θ ≤ θ)
    (t : Time) :
    ContinuousAt (fun θ : Time => Immigration.expNegExtended (∫⁻ s in Icc (0 : ℝ) (t : ℝ),
      Immigration.phi I (u (t-Real.toNNReal s) θ) ∂volume)) 0 ∧
    (∫⁻ s in Icc (0 : ℝ) (t : ℝ), Immigration.phi I (u (t-Real.toNNReal s) 0) ∂volume) = 0 := by
  have hm : Monotone (Immigration.phi I) := by
    intro a b hab
    refine add_le_add (mul_le_mul' le_rfl (ENNReal.coe_le_coe.mpr hab)) (lintegral_mono ?_)
    intro z
    unfold Immigration.kernel
    have hR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hR z.coe_nonneg))) _)
  have h0 : Immigration.phi I 0 = 0 := by simp [Immigration.phi,Immigration.kernel]
  let F : Time → Mass := fun θ => ∫⁻ s in Icc (0 : ℝ) (t : ℝ), Immigration.phi I (u (t-Real.toNNReal s) θ) ∂volume
  let A : Mass := volume (Icc (0 : ℝ) (t : ℝ))
  have hA : A ≠ ⊤ := by simp [A, Real.volume_Icc]
  have hBound (θ : Time) : F θ ≤ Immigration.phi I θ * A := by
    calc
      F θ ≤ ∫⁻ _ in Icc (0 : ℝ) (t : ℝ), Immigration.phi I θ ∂volume :=
        lintegral_mono fun s => hm (hU _ _)
      _ = _ := by simp [A, Measure.restrict_apply]
  have hF0 : F 0 = 0 := by simpa [h0] using hBound 0
  refine ⟨?_,hF0⟩
  have hb : Tendsto (fun θ => Immigration.phi I θ * A) (nhds 0) (nhds 0) := by
    have H : Tendsto (Immigration.phi I) (nhds 0) (nhds (Immigration.phi I 0)) :=
      (Kyprianou.Ch10.Grey.immigration_cumulant_continuous_at_zero I).tendsto
    rw [h0] at H
    simpa [Function.comp_def] using (ENNReal.continuousAt_mul_const (a := A) (b := 0) (Or.inl hA)).tendsto.comp H
  have hF : ContinuousAt F 0 := by
    rw [ContinuousAt,hF0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => zero_le) hBound
  have hE : Immigration.expNegExtended = expNegMass 1 := by
    funext z
    by_cases hz : z = ⊤ <;> simp [Immigration.expNegExtended,expNegMass,hz]
  rw [hE]
  exact (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous 1 zero_lt_one).1.continuousAt.comp hF
