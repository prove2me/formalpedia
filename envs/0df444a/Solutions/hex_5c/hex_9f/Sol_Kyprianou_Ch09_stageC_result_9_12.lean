-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_12
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:37:25.656014+00:00
-- url     : https://prove2.me/submissions/c7441c2c-b714-4638-8b6d-cfd194ba3550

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
import Theorems.hex_fe.hex_eb.Thm_Kyprianou_Ch09_B1_sourceRussianCandidateKinkV1
import Theorems.hex_4c.hex_69.Thm_Kyprianou_Ch09_B1_sourceRussianGapFromTiltV1
import Theorems.hex_33.hex_38.Thm_Kyprianou_Ch09_B1_sourceRussianCandidateConvexV1
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09 Kyprianou.Ch09.B1

private theorem russianFitFromScale (ψ : ℝ → ℝ) (q d θ : ℝ) (W : ℝ → ℝ)
    (hq : 0 < q) (hqd : q < d) (hθ : 1 < θ)
    (hW : IsScale ψ q W) (hW0 : W 0 = 1 / d)
    (hTilt : MonotoneOn (fun x => Real.exp (-θ * x) * W x) (Ici 0)) :
    let z := russianThreshold q W
    let v := fun x : ℝ => Real.exp x * scaleZ q W (z - x)
    0 < z ∧ ConvexOn ℝ (Ici 0) v ∧
      ContinuousAt v z ∧
      DifferentiableWithinAt ℝ v (Iic z) z ∧
      DifferentiableWithinAt ℝ v (Ici z) z ∧
      derivWithin v (Iic z) z = derivWithin v (Ici z) z - q / d * Real.exp z ∧
      ¬ SmoothFitAt v z := by
  intro z v
  have hd : 0 < d := hq.trans hqd
  have hW0p : 0 < W 0 := by rw [hW0]; exact one_div_pos.mpr hd
  have hC := (sourceRussianScaleZBasicV1 q W hq.le hW.2.2.1 hW.2.1).1
  obtain ⟨hAnti, hCross⟩ := sourceRussianGapFromTiltV1 q θ W hq hθ hW0p hW.2.1 hW.2.2.1 hTilt
  have hCont : ContinuousOn (fun x => scaleZ q W x - q * W x) (Ici 0) :=
    hC.continuousOn.sub (continuousOn_const.mul hW.2.2.1)
  have hGap0 : q * W 0 < 1 := by
    rw [hW0, mul_one_div, div_lt_iff₀ hd, one_mul]
    exact hqd
  obtain ⟨hz, hz0⟩ := sourceRussianThresholdRootV1 q W hCont hGap0 hCross
  have hConv := sourceRussianCandidateConvexV1 q z W hq.le hz hW.2.2.1 hW0p.le hC
    (hAnti.mono (fun _ hx => hx.1)) hz0.ge
  exact ⟨hz, hConv,
    sourceRussianCandidateKinkV1 q d z W hq hd hW.1 hW.2.2.1 hW0⟩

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
    (hsmall : q < d) (hScale : B1.IsScale ψ q W),
    let z := B1.russianThreshold q W
    let v := fun x : ℝ => Real.exp x * B1.scaleZ q W (z - x)
    0 < z ∧ ConvexOn ℝ (Set.Ici 0) v ∧
      ContinuousAt v z ∧
      DifferentiableWithinAt ℝ v (Set.Iic z) z ∧
      DifferentiableWithinAt ℝ v (Set.Ici z) z ∧
      derivWithin v (Set.Iic z) z =
        derivWithin v (Set.Ici z) z - q / d * Real.exp z ∧
      ¬ B1.SmoothFitAt v z := by
  intro Ω m P pp F X ψ d S jumpMeasure q W hX hBV _ hq hq0 hsmall hScale
  have hBVψ := hBV.2.2.2.2.2
  have hSlope := B1.sourceBVExponentSlopeAtInfinityV2 jumpMeasure ψ d hBVψ
  have hNA := B1.sourceNotAntitoneOfPositiveExponentSlopeV1
    P X ψ d hX.1.start_zero hBV.2.2.1 hBV.1 hSlope
  obtain ⟨D, hDX, hDG, hDψ⟩ := bvSourceModelToChapterEightV1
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
    B1.sourceRussianTiltFromChapterEightV1 P D ψ q W V hDψ hScale hV hDom hq
  have hW0 := B1.sourceScaleOriginFromAsymptoticSlopeV1 ψ q d W hBV.1 hScale hMon hSlope
  exact russianFitFromScale ψ q d (Phi ψ q) W hq0 hsmall hφ hScale hW0 hTilt
