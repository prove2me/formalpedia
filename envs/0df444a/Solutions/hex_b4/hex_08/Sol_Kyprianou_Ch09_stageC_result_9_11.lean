-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_11
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T02:24:06.407612+00:00
-- url     : https://prove2.me/submissions/562b5c6d-6838-45cc-a089-402fda7d8c61

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_35.hex_f6.Thm_Kyprianou_Ch09_B1_sourceBVExponentSlopeAtInfinityV2
import Theorems.hex_30.hex_e3.Thm_Kyprianou_Ch09_B1_sourceNotAntitoneOfPositiveExponentSlopeV1
import Theorems.hex_9a.hex_8f.Thm_Kyprianou_Ch09_bvSourceModelToChapterEightV1
import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Theorems.hex_23.hex_40.Thm_Kyprianou_Ch08_StageB_source_result81_law_laplace_convex
import Theorems.hex_79.hex_5c.Thm_Kyprianou_Ch09_convexPositiveDiscountTransformThresholdV1
import Theorems.hex_d7.hex_cb.Thm_Kyprianou_Ch09_sourceScaleEqChapterEightV1
import Theorems.hex_f9.hex_d9.Thm_Kyprianou_Ch09_B1_sourceRussianTiltFromChapterEightV1
import Theorems.hex_76.hex_a6.Thm_Kyprianou_Ch09_B1_sourceScaleOriginFromAsymptoticSlopeV1
import Theorems.hex_93.hex_40.Thm_Kyprianou_Ch09_B1_sourceRussianScaleZBasicV1
import Theorems.hex_7a.hex_f8.Thm_Kyprianou_Ch09_B1_sourceRussianThresholdZeroV1
import Theorems.hex_c3.hex_25.Thm_Kyprianou_Ch09_B1_sourceRussianImmediateOptimalV1
import Theorems.hex_50.hex_f2.Thm_Kyprianou_Ch09_B1_sourceRussianThresholdRootV1
import Theorems.hex_4c.hex_69.Thm_Kyprianou_Ch09_B1_sourceRussianGapFromTiltV1
import Theorems.hex_a1.hex_2a.Thm_Kyprianou_Ch09_B1_sourceRussianBorelKernelV1
import Theorems.hex_ba.hex_be.Thm_Kyprianou_Ch09_B1_sourceBVGoodPathsV1
import Theorems.hex_5d.hex_73.Thm_Kyprianou_Ch09_B1_sourceRussianWHFreshV1
import Theorems.hex_e5.hex_63.Thm_Kyprianou_Ch09_B1_sourceRussianContinuationV1
import Theorems.hex_a8.hex_fb.Thm_Kyprianou_Ch09_B1_sourceRussianStrictDrawdownAdmissibleV1
import Theorems.hex_aa.hex_b0.Thm_Kyprianou_Ch09_B1_sourceRussianStrictDrawdownFiniteOfBlockV1
import Theorems.hex_09.hex_a0.Thm_Kyprianou_Ch09_sourceBVNegativeTailsFromStrictExponentLossV1
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09
open Kyprianou.Ch09.B1

/-- The exact source Theorem 9.11, with immediate stopping on the
zero-barrier boundary and the first strict drawdown in the positive case. -/
theorem solution :
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ)
    (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (jumpMeasure : Measure ℝ)
    (q : ℝ) (W : ℝ → ℝ)
    (hX : B1.SourceModel P X F)
    (hBV : B1.IsBVNegativeLevy P X ψ d S jumpMeasure)
    (hDiffuse : B1.IsAtomlessPositiveJumpMeasure jumpMeasure)
    (hq : ψ 1 < q) (hq0 : 0 < q)
    (hScale : B1.IsScale ψ q W),
    0 ≤ B1.russianThreshold q W ∧
    ∀ x : ℝ, 0 ≤ x →
      B1.russianValue P F X q x =
        Real.exp x * B1.scaleZ q W (B1.russianThreshold q W - x) ∧
      (d ≤ q →
        B1.russianValue P F X q x = Real.exp x ∧
        (∫ ω, B1.russianGain X q x (fun _ => 0) ω ∂P) = Real.exp x) ∧
      (q < d →
        B1.AdmissibleFiniteStop P F
          (B1.russianOptimalStop X q d x W) ∧
        (∫ ω, B1.russianGain X q x
            (B1.russianOptimalStop X q d x W) ω ∂P) =
          B1.russianValue P F X q x) := by
  intro Ω m P pp F X ψ d S jumpMeasure q W hX hBV _ hq hq0 hW
  have hBVψ := hBV.2.2.2.2.2
  have hSlope := sourceBVExponentSlopeAtInfinityV2 jumpMeasure ψ d hBVψ
  have hNA := sourceNotAntitoneOfPositiveExponentSlopeV1
    P X ψ d hX.1.start_zero hBV.2.2.1 hBV.1 hSlope
  obtain ⟨D, hDX, _, hDψ⟩ := bvSourceModelToChapterEightV1
    P F X ψ d S jumpMeasure hX hBV hNA
  obtain ⟨V, hV, _⟩ := source_result81_scale_exists_positive Ω P D ψ hDψ
  have hConv := source_result81_law_laplace_convex Ω P D ψ hDψ
  have hzero : ψ 0 = 0 := by
    rw [hBVψ 0 le_rfl]
    simp
  have hRoot := (hV q hq0.le).1
  have hDom : IsScaleTransformDomainBridge ψ q :=
    ⟨hRoot, convexPositiveDiscountTransformThresholdV1 ψ q (Phi ψ q)
      hConv hzero hq0 hRoot.2.1.1 hRoot.2.1.2⟩
  obtain ⟨hφ, hMon, hTilt⟩ :=
    sourceRussianTiltFromChapterEightV1 P D ψ q W V hDψ hW hV hDom hq
  have hW0 := sourceScaleOriginFromAsymptoticSlopeV1 ψ q d W hBV.1 hW hMon hSlope
  obtain ⟨hZC,hZzero,_⟩ := sourceRussianScaleZBasicV1 q W hq0.le hW.2.2.1 hW.2.1
  by_cases hdq : d ≤ q
  · have hz := sourceRussianThresholdZeroV1 q d W hBV.1 hdq hW0
    refine ⟨hz.symm.le,?_⟩
    intro x hx
    obtain ⟨hv,hstop⟩ := sourceRussianImmediateOptimalV1 P F X ψ d S jumpMeasure q x hBV hdq hx
    refine ⟨?_, fun _ => ⟨hv,hstop⟩, fun hh => (not_lt_of_ge hdq hh).elim⟩
    rw [hz, hv, hZzero _ (by linarith), mul_one]
  · have hqd : q < d := lt_of_not_ge hdq
    let z := russianThreshold q W
    have hW0p : 0 < W 0 := by rw [hW0]; exact one_div_pos.mpr hBV.1
    obtain ⟨_,hCross⟩ := sourceRussianGapFromTiltV1 q (Phi ψ q) W
      hq0 hφ hW0p hW.2.1 hW.2.2.1 hTilt
    have hCont : ContinuousOn (fun u => scaleZ q W u - q * W u) (Ici 0) :=
      hZC.continuousOn.sub (continuousOn_const.mul hW.2.2.1)
    have hGap0 : q * W 0 < 1 := by
      rw [hW0, mul_one_div, div_lt_iff₀ hBV.1, one_mul]
      exact hqd
    obtain ⟨hz,hz0⟩ := sourceRussianThresholdRootV1 q W hCont hGap0 hCross
    obtain ⟨H,hHm,hH⟩ := sourceRussianBorelKernelV1 z
    obtain ⟨hXm,hG⟩ := sourceBVGoodPathsV1 P F X ψ d S jumpMeasure hX hBV
    have hVq := (sourceScaleEqChapterEightV1 ψ q W (V q) hW (hV q hq0.le) hDom).symm
    have hFresh := sourceRussianWHFreshV1 P D ψ q z W V hDψ hV hVq hq0 hφ hW hz0
      (by simpa only [hDX] using hXm) (by simpa only [hDX] using hG) H hHm hH
    rw [hDX] at hFresh
    obtain ⟨Δ,hΔ,hNeg⟩ := sourceBVNegativeTailsFromStrictExponentLossV1 P F X S ψ d jumpMeasure
      hX hBV (hq.trans hqd) (-z) (neg_neg_of_pos hz)
    refine ⟨hz.le,?_⟩
    intro x hx
    have hτ : AdmissibleFiniteStop P F (firstStrictReflectedAbove X x z) :=
      ⟨sourceRussianStrictDrawdownAdmissibleV1 P F X ψ d S jumpMeasure x z hX hBV hz,
        sourceRussianStrictDrawdownFiniteOfBlockV1 P F X ψ d S jumpMeasure x z Δ hX hBV hΔ hNeg.ne'⟩
    obtain ⟨hv,hopt⟩ := sourceRussianContinuationV1 P F X ψ d S jumpMeasure q x z W
      hX hBV hq hq0 hx hW hZC H hHm hH hFresh hτ
    refine ⟨hv,fun hh => (hdq hh).elim,fun _ => ?_⟩
    have he : russianOptimalStop X q d x W = firstStrictReflectedAbove X x z := by
      funext w
      exact if_neg hdq
    rw [he]
    exact ⟨hτ,hopt.trans hv.symm⟩
