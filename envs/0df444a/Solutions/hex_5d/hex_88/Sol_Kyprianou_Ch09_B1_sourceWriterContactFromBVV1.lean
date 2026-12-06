-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceWriterContactFromBVV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T04:21:13.736864+00:00
-- url     : https://prove2.me/submissions/b4cd97e6-4256-47de-af03-bf8189be4325

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_35.hex_f6.Thm_Kyprianou_Ch09_B1_sourceBVExponentSlopeAtInfinityV2
import Theorems.hex_30.hex_e3.Thm_Kyprianou_Ch09_B1_sourceNotAntitoneOfPositiveExponentSlopeV1
import Theorems.hex_9a.hex_8f.Thm_Kyprianou_Ch09_bvSourceModelToChapterEightV1
import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Theorems.hex_ba.hex_be.Thm_Kyprianou_Ch09_B1_sourceBVGoodPathsV1
import Theorems.hex_db.hex_0c.Thm_Kyprianou_Ch09_B1_sourceRussianWHInputsV1
import Theorems.hex_2b.hex_83.Thm_Kyprianou_Ch09_B1_sourceWriterContactFromClockV1

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09 Kyprianou.Ch09.B1
set_option autoImplicit false

/-- Recover the exact exercise writer rule on the real BV source, with no
drift-to-infinity condition and no need for an extra regularity hypothesis. -/
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ)
    (J : Measure ℝ) (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (x q : ℝ) (hx : 0 ≤ x) (hq : 0 < q) :
    let σ := fun w => sInf {v : WithTop ℝ≥0 | ∃ t : ℝ≥0,
      0 < t ∧ max x (pathSupAt X (↑t : WithTop ℝ≥0) w) - X t w = 0 ∧ v = (t : WithTop ℝ≥0)}
    AdmissibleStop F σ ∧
      ∀ᵐ w ∂P, σ w = tauPlus X x w ∧ (x = 0 → σ w = 0) ∧
        (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ w → max x (pathSupAt X (↑t : WithTop ℝ≥0) w) = x) ∧
        ∀ t : ℝ≥0, σ w = (t : WithTop ℝ≥0) → X t w = max x (pathSupAt X (↑t : WithTop ℝ≥0) w) := by
  have hBVψ := hBV.2.2.2.2.2
  have hSlope := sourceBVExponentSlopeAtInfinityV2 J ψ d hBVψ
  have hNA := sourceNotAntitoneOfPositiveExponentSlopeV1
    P X ψ d hX.1.start_zero hBV.2.2.1 hBV.1 hSlope
  obtain ⟨D, hDX, _, hDψ⟩ := bvSourceModelToChapterEightV1 P F X ψ d S J hX hBV hNA
  obtain ⟨V,hV,_⟩ := source_result81_scale_exists_positive Ω P D ψ hDψ
  have hRoot := (hV q hq.le).1
  have hzero : ψ 0 = 0 := by
    rw [hBVψ 0 le_rfl]
    simp
  have hφ : 0 < Phi ψ q := by
    by_contra! h
    have he := le_antisymm h hRoot.2.1.1
    have hq' := hRoot.2.1.2
    rw [he,hzero] at hq'
    exact hq.ne' hq'.symm
  have hB : ∀ᵐ w ∂P, ∀ t : ℝ≥0, BddAbove ((fun s => D.X s w) '' Icc 0 t) := by
    rw [hDX]
    exact (sourceBVGoodPathsV1 P F X ψ d S J hX hBV).2.mono (fun _ hw => hw.2.2)
  obtain ⟨hm,_,_,hL,_,_⟩ := sourceRussianWHInputsV1
    P D ψ q (V q) V hDψ hV rfl hq hφ hB
  rw [hDX] at hm hL
  exact sourceWriterContactFromClockV1 P F X ψ d S J hX hBV x q (Phi ψ q) hx hq hm hL
