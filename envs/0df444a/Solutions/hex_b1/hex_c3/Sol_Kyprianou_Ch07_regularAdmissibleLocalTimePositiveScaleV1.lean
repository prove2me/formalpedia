-- Prove2me | solution 1 for Kyprianou.Ch07.regularAdmissibleLocalTimePositiveScaleV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T16:05:15.095721+00:00
-- url     : https://prove2.me/submissions/3992067b-03e6-4064-b95c-cb017a309039

import Mathlib
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Positive rescaling preserves an admissible local time in the regular case. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hR : IsRegularFor P X 0 (Ici 0))
    (c : NNReal) (hc : 0 < c) :
    IsAdmissibleLocalTimeAtMaximum P F X (fun t w => c * L t w) := by
  classical
  let M (t : NNReal) (w : Ω) := c * L t w
  have hc0 : (c:ENNReal) ≠ 0 := by exact_mod_cast hc.ne'
  have hmul (a b : NNReal) : c * a - c * b = c * (a-b) := by
    exact (mul_tsub c a b).symm
  have hSupport (w : Ω) (hw : HasLocalTimeSupportAtMaximum X L w)
      (h0 : L 0 w = 0) : HasLocalTimeSupportAtMaximum X M w := by
    obtain ⟨f,hf,hfs⟩ := hw
    refine ⟨c • f,?_,?_⟩
    · intro t
      change (c:ℝ) * f t = ((c * L t w:NNReal):ℝ)
      rw [hf,NNReal.coe_mul]
    · have h0' : M 0 w = 0 := by simp [M,h0]
      simp only [h0,NNReal.coe_zero,ENNReal.ofReal_zero,zero_smul,add_zero] at hfs
      simp only [h0',NNReal.coe_zero,ENNReal.ofReal_zero,zero_smul,add_zero]
      rw [StieltjesFunction.measure_smul]
      have hs : (c • f.measure).support = f.measure.support := by
        ext x
        simp only [Measure.mem_support_iff,Measure.smul_apply]
        change (∃ᶠ u : Set NNReal in (𝓝 x).smallSets, 0 < (c:ENNReal)*f.measure u) ↔ _
        simp only [pos_iff_ne_zero,ne_eq,mul_eq_zero,hc0,false_or]
      rw [hs,hfs]
  have hReg : LocalTimeRegeneration P F X M := by
    intro T hT hContact A hA B hB
    let scale (p : NNReal → ℝ × ℝ × NNReal) : NNReal → ℝ × ℝ × NNReal :=
      fun u => ((p u).1,(p u).2.1,c*(p u).2.2)
    have hs : Measurable scale := by
      apply measurable_pi_lambda
      intro u
      dsimp [scale]
      fun_prop
    have hO (w : Ω) : OriginalLocalTimeTriple X M w = scale (OriginalLocalTimeTriple X L w) := by
      funext u
      simp only [OriginalLocalTimeTriple,scale,M,hmul]
    have hS (w : Ω) : ShiftedLocalTimeTriple X M T w = scale (ShiftedLocalTimeTriple X L T w) := by
      by_cases h : T w = ⊤
      · simp [ShiftedLocalTimeTriple,h,scale]
      · funext u
        simp only [ShiftedLocalTimeTriple,h,if_false,scale,M,hmul]
    have h := hL.2.2.2.2.2.1 T hT hContact A hA (scale ⁻¹' B) (hs hB)
    simpa only [Set.mem_preimage,← hO,← hS] using h
  refine ⟨hL.1,hL.2.1,?_,?_,?_,hReg,?_,?_⟩
  · intro t
    exact measurable_const.mul (hL.2.2.1 t)
  · filter_upwards [hL.2.2.2.1,hL.2.2.2.2.2.2.1 hR] with w hw hz
    refine ⟨?_,?_,hSupport w hw.2.2 hz.2⟩
    · intro t
      exact continuousWithinAt_const.mul (hw.1 t)
    · intro s t hst
      exact mul_le_mul_of_nonneg_left (hw.2.1 hst) (show (0:NNReal) ≤ c from zero_le)
  · obtain ⟨t,ht⟩ := hL.2.2.2.2.1
    exact ⟨t,by simpa [M,mul_ne_zero,hc.ne'] using ht⟩
  · intro _
    filter_upwards [hL.2.2.2.2.2.2.1 hR] with w hw
    exact ⟨continuous_const.mul hw.1,by simp [hw.2]⟩
  · intro hi
    unfold IsRegularFor at hR
    unfold IsIrregularFor at hi
    rw [hR] at hi
    exact (one_ne_zero hi).elim
