-- Prove2me | solution 1 for RefractedLevy2010.Bridges.zeroScaleBoundFromMean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:45:03.036697+00:00
-- url     : https://prove2.me/submissions/c84c3577-84d7-4761-865c-c184340bcd3c

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology
noncomputable section

theorem solution (ψ W : ℝ → ℝ) (m b : ℝ) (hm : 0 < m) (hb : 0 ≤ b)
    (hS : Tendsto (fun θ : ℝ => ψ θ/θ) (𝓝[>] 0) (𝓝 m))
    (hψ : ∀ θ > 0, 0 < ψ θ) (hW : IsScale ψ 0 W) :
    W b ≤ m⁻¹ := by
  have hB (θ : ℝ) (hθ : 0 < θ) : W b ≤ (ψ θ/θ)⁻¹*Real.exp (θ*b) := by
    obtain ⟨hi,ht⟩ := hW.2.2.2.2 θ hθ.le (hψ θ hθ)
    have hi' := hi.mono_set (Ioi_subset_Ioi hb)
    have hNonneg : ∀ᵐ z ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ Real.exp (-θ*z)*W z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with z hz
      exact mul_nonneg (Real.exp_pos _).le (hW.2.1 z hz.le)
    have hA : (∫ z in Ioi b,Real.exp (-θ*z)*W z) ≤ (ψ θ)⁻¹ := by
      rw [← sub_zero (ψ θ),← ht]
      exact setIntegral_mono_set hi hNonneg (Eventually.of_forall (Ioi_subset_Ioi hb))
    have hM : (∫ z in Ioi b,Real.exp (-θ*z)*W b) ≤ ∫ z in Ioi b,Real.exp (-θ*z)*W z := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (Real.exp_pos _).le (hW.2.1 _ hb)) hi' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with z hz
      exact mul_le_mul_of_nonneg_left (hW.2.2.2.1
        (mem_Ici.mpr hb) (mem_Ici.mpr (hb.trans hz.le)) hz.le) (Real.exp_pos _).le
    rw [integral_mul_const,integral_exp_mul_Ioi (neg_neg_of_pos hθ)] at hM
    have hM' : Real.exp (-θ*b)/θ*W b ≤ (ψ θ)⁻¹ := by
      rw [neg_div_neg_eq] at hM
      exact hM.trans hA
    have hQ := mul_le_mul_of_nonneg_right hM' (mul_nonneg hθ.le (Real.exp_pos (θ*b)).le)
    have hEq : Real.exp (-θ*b)/θ*W b*(θ*Real.exp (θ*b)) = W b := by
      have he : Real.exp (-θ*b)*Real.exp (θ*b) = 1 := by rw [← Real.exp_add,show -θ*b+θ*b=0 from by ring,Real.exp_zero]
      calc
        _ = (Real.exp (-θ*b)*Real.exp (θ*b))*W b := by field_simp [hθ.ne']
        _ = _ := by rw [he,one_mul]
    rw [hEq] at hQ
    rw [inv_div]
    convert hQ using 1 <;> first | rfl | ring
  have hh : Tendsto (fun θ : ℝ => (ψ θ/θ)⁻¹*Real.exp (θ*b)) (𝓝[>] 0) (𝓝 (m⁻¹)) := by
    have hT : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hE := ((hS.inv₀ hm.ne').mul ((hT.mul_const b).rexp))
    simpa only [zero_mul,Real.exp_zero,mul_one] using hE
  exact ge_of_tendsto hh (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hB t ht)
