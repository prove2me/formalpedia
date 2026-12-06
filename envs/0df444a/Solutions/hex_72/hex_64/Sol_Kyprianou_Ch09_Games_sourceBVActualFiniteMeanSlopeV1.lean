-- Prove2me | solution 1 for Kyprianou.Ch09.Games.sourceBVActualFiniteMeanSlopeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T00:51:47.702313+00:00
-- url     : https://prove2.me/submissions/e790b8ca-1c05-4245-a10d-d8feb25db7e1

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_b6.hex_be.Thm_Kyprianou_Ch06_finiteMeanRightMGFSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope


open MeasureTheory Set Filter Topology Kyprianou.Ch09.B1 Kyprianou.Ch08.StageB
open scoped NNReal Topology
set_option autoImplicit false

/-- At a positive finite right slope, replacing the exponential increment
by its logarithmic exponent leaves the slope unchanged. -/
private theorem privatePositiveExpSlopeToPsi (ψ : ℝ → ℝ) (m : ℝ) (hm : 0 < m)
    (h : Tendsto (fun u : ℝ => (Real.exp (ψ u)-1) / u) (𝓝[>] 0) (𝓝 m)) :
    Tendsto (fun u : ℝ => ψ u / u) (𝓝[>] 0) (𝓝 m) := by
  let A := fun u : ℝ => (Real.exp (ψ u)-1) / u
  let B := fun u : ℝ => Real.exp (ψ u)-1
  have hA : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 m) := h
  have hp : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), B u = u * A u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hne : u ≠ 0 := (show 0 < u from hu).ne'
    simp only [A, B]
    field_simp
  have hzero : Tendsto (fun u : ℝ => u) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hB : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply (show Tendsto (fun u => u*A u) (𝓝[>] (0:ℝ)) (𝓝 0) by
      simpa only [zero_mul] using hzero.mul hA).congr'
    exact hp.mono fun _ hu => hu.symm
  have hBp : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), 0 < B u := by
    filter_upwards [hp, self_mem_nhdsWithin, hA.eventually (Ioi_mem_nhds hm)]
      with u he hu hAu
    exact he.symm ▸ mul_pos (show 0 < u from hu) (show 0 < A u from hAu)
  have hNB : Tendsto B (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hB,hBp⟩
  have hlog : Tendsto (fun y : ℝ => Real.log (1+y)/y) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using
      (Real.hasDerivAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto_slope_zero_right
  have hc : Tendsto (fun u => (Real.log (1+B u)/B u)*A u) (𝓝[>] (0:ℝ)) (𝓝 m) := by
    simpa only [Function.comp_def,one_mul] using (hlog.comp hNB).mul hA
  apply hc.congr'
  filter_upwards [hBp, self_mem_nhdsWithin] with u hp' hu
  have hb : B u ≠ 0 := hp'.ne'
  have hLog : Real.log (1+B u) = ψ u := by
    have he : 1+B u = Real.exp (ψ u) := by dsimp [B]; ring
    rw [he,Real.log_exp]
  rw [hLog, show A u = B u / u from rfl]
  field_simp

/-- The derivative at zero of the actual cumulant is the mean, and for a
bounded-variation source this is its drift minus the mean subordinator. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X S : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (J : Measure ℝ)
    (hBV : IsBVNegativeLevy P X ψ d S J) (hS : Integrable (S 1) P)
    (hμ : (∫ w, S 1 w ∂P) < d) :
    ψ 0 = 0 ∧ HasPositiveFiniteRightPsiSlope ψ (d - ∫ w, S 1 w ∂P) := by
  rcases hBV with ⟨hd,_,hMom,hEq,_,hJump⟩
  have h0 := hJump 0 le_rfl
  simp only [mul_zero,zero_mul,neg_zero,Real.exp_zero,sub_self,integral_zero] at h0
  have hE : X 1 =ᵐ[P] fun w => d - S 1 w := by
    filter_upwards [hEq] with w hw
    simpa using hw 1
  have hi := ((integrable_const (μ := P) d).sub hS).congr hE.symm
  have he : (∫ w, X 1 w ∂P) = d - ∫ w, S 1 w ∂P := by
    rw [integral_congr_ae hE, integral_sub (integrable_const d) hS]
    simp [measureReal_def]
  have hExp : Integrable (fun w => Real.exp (X 1 w)) P := by
    simpa only [one_mul] using (hMom 1 zero_le_one 1).1
  have hConv := Kyprianou.Ch06.finiteMeanRightMGFSlope P (X 1) hi hExp
  rw [he] at hConv
  have hLimit : Tendsto (fun u : ℝ => (Real.exp (ψ u) - 1) / u) (𝓝[>] 0)
      (𝓝 (d - ∫ w, S 1 w ∂P)) := by
    refine hConv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [(hMom u (show 0 < u from hu).le 1).2,NNReal.coe_one,one_mul]
  refine ⟨h0, sub_pos.mpr hμ,?_⟩
  simpa only [h0,sub_zero] using privatePositiveExpSlopeToPsi
    ψ (d - ∫ w, S 1 w ∂P) (sub_pos.mpr hμ) hLimit
