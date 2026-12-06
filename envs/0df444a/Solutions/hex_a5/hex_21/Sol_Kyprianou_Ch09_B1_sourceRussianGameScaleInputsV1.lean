-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianGameScaleInputsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:24:52.594558+00:00
-- url     : https://prove2.me/submissions/fcd1b497-25c4-49d8-9b38-da8e0867bb36

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_35.hex_f6.Thm_Kyprianou_Ch09_B1_sourceBVExponentSlopeAtInfinityV2
import Theorems.hex_30.hex_e3.Thm_Kyprianou_Ch09_B1_sourceNotAntitoneOfPositiveExponentSlopeV1
import Theorems.hex_9a.hex_8f.Thm_Kyprianou_Ch09_bvSourceModelToChapterEightV1
import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Theorems.hex_23.hex_40.Thm_Kyprianou_Ch08_StageB_source_result81_law_laplace_convex
import Theorems.hex_79.hex_5c.Thm_Kyprianou_Ch09_convexPositiveDiscountTransformThresholdV1
import Theorems.hex_f9.hex_d9.Thm_Kyprianou_Ch09_B1_sourceRussianTiltFromChapterEightV1
import Theorems.hex_76.hex_a6.Thm_Kyprianou_Ch09_B1_sourceScaleOriginFromAsymptoticSlopeV1
import Theorems.hex_93.hex_40.Thm_Kyprianou_Ch09_B1_sourceRussianScaleZBasicV1
import Theorems.hex_50.hex_f2.Thm_Kyprianou_Ch09_B1_sourceRussianThresholdRootV1
import Theorems.hex_4c.hex_69.Thm_Kyprianou_Ch09_B1_sourceRussianGapFromTiltV1
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09 Kyprianou.Ch09.B1

/-- Shared analytic inputs for the small-discount Russian game. The BV law
is enough: in particular no atomlessness is required for the jump measure. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ)
    (J : Measure ℝ) (q : ℝ) (W : ℝ → ℝ) (hX : SourceModel P X F)
    (hBV : IsBVNegativeLevy P X ψ d S J) (hq : ψ 1 < q) (hq0 : 0 < q)
    (hqd : q < d) (hW : IsScale ψ q W) :
    ∃ D : SpectrallyNegativeModel Ω P, D.X = X ∧
    IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ ∧
    ∃ V : ℝ → ℝ → ℝ, HasSourceScaleFamily ψ V ∧ IsScaleTransformDomainBridge ψ q ∧
      1 < Phi ψ q ∧ MonotoneOn W (Ici 0) ∧
      MonotoneOn (fun u => Real.exp (-Phi ψ q*u)*W u) (Ici 0) ∧
      W 0 = 1/d ∧ 0 < russianThreshold q W ∧
      scaleZ q W (russianThreshold q W) = q * W (russianThreshold q W) := by
  have hBVψ := hBV.2.2.2.2.2
  have hSlope := sourceBVExponentSlopeAtInfinityV2 J ψ d hBVψ
  have hNA := sourceNotAntitoneOfPositiveExponentSlopeV1
    P X ψ d hX.1.start_zero hBV.2.2.1 hBV.1 hSlope
  obtain ⟨D, hDX, _, hDψ⟩ := bvSourceModelToChapterEightV1 P F X ψ d S J hX hBV hNA
  obtain ⟨V, hV, _⟩ := source_result81_scale_exists_positive Ω P D ψ hDψ
  have hConv := source_result81_law_laplace_convex Ω P D ψ hDψ
  have hzero : ψ 0 = 0 := by rw [hBVψ 0 le_rfl]; simp
  have hRoot := (hV q hq0.le).1
  have hDom : IsScaleTransformDomainBridge ψ q :=
    ⟨hRoot, convexPositiveDiscountTransformThresholdV1 ψ q (Phi ψ q)
      hConv hzero hq0 hRoot.2.1.1 hRoot.2.1.2⟩
  obtain ⟨hφ,hMon,hTilt⟩ := sourceRussianTiltFromChapterEightV1 P D ψ q W V hDψ hW hV hDom hq
  have hW0 := sourceScaleOriginFromAsymptoticSlopeV1 ψ q d W hBV.1 hW hMon hSlope
  have hW0p : 0 < W 0 := by rw [hW0]; exact one_div_pos.mpr hBV.1
  have hZc := (sourceRussianScaleZBasicV1 q W hq0.le hW.2.2.1 hW.2.1).1
  have hCross := (sourceRussianGapFromTiltV1 q (Phi ψ q) W
    hq0 hφ hW0p hW.2.1 hW.2.2.1 hTilt).2
  have hCont : ContinuousOn (fun u => scaleZ q W u - q * W u) (Ici 0) :=
    hZc.continuousOn.sub (continuousOn_const.mul hW.2.2.1)
  have hGap0 : q * W 0 < 1 := by rw [hW0, mul_one_div, div_lt_iff₀ hBV.1, one_mul]; exact hqd
  obtain ⟨ha, ha0⟩ := sourceRussianThresholdRootV1 q W hCont hGap0 hCross
  exact ⟨D,hDX,hDψ,V,hV,hDom,hφ,hMon,hTilt,hW0,ha,ha0⟩
