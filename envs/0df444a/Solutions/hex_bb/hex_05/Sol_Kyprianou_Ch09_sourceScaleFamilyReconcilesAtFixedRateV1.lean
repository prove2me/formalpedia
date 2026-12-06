-- Prove2me | solution 1 for Kyprianou.Ch09.sourceScaleFamilyReconcilesAtFixedRateV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:26:43.092226+00:00
-- url     : https://prove2.me/submissions/486f4008-dfff-4a4e-bd19-688d19070d4c

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Theorems.hex_d7.hex_cb.Thm_Kyprianou_Ch09_sourceScaleEqChapterEightV1

open MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
set_option autoImplicit false

/-- Extend the actual Chapter 9 witness at one rate to a compatible Chapter 8 family. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (q : ℝ) (W : ℝ → ℝ) (hW : Kyprianou.Ch09.B1.IsScale ψ q W)
    (hDom : IsScaleTransformDomainBridge ψ q) :
    ∃ V : ℝ → ℝ → ℝ, HasSourceScaleFamily ψ V ∧ (V q = W) ∧
      ∀ r a : ℝ, 0 ≤ r → 0 < a → 0 < V r a := by
  obtain ⟨V,hV,hPos⟩ := source_result81_scale_exists_positive Ω P D ψ hψ
  have hsame := Kyprianou.Ch09.sourceScaleEqChapterEightV1 ψ q W (V q) hW
    (hV q hDom.1.1) hDom
  exact ⟨V,hV,hsame.symm,hPos⟩
