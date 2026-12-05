-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_positive_esscher_strip
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:57:15.698783+00:00
-- url     : https://prove2.me/submissions/7b50c789-4652-4d95-bf0f-ebe4690aeb98

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_9e.hex_f5.Thm_Kyprianou_Ch08_StageB_sourceSNModelCompletionV1
import Theorems.hex_bd.hex_0c.Thm_Kyprianou_Ch08_StageB_realIntegralDescendsFromCompletionV1
import Theorems.hex_d0.hex_8c.Thm_Kyprianou_Ch08_StageB_positive_moment_laplace_completion
import Theorems.hex_77.hex_ee.Thm_Kyprianou_Ch08_StageB_positive_esscher_strip_on_complete
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (x c p : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ c) (hp : 0 < p) (hφc : c < Phi ψ p) :
    (∫ w, downEsscherPayoff D.X p c x w ∂P) =
      Real.exp (c*x) * (1 + (p-ψ c) * ∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W p y) -
      (p-ψ c)/(Phi ψ p-c)*W p x := by
  letI : IsProbabilityMeasure P.completion := ⟨by
    change P (Set.univ : Set Ω) = 1
    exact measure_univ⟩
  obtain ⟨Dc,hX,_,_⟩ := sourceSNModelCompletionV1 Ω P D
  have hVc := positive_moment_laplace_completion Ω P D ψ hψ Dc hX
  have hψc : ψ c < p := by
    obtain ⟨F,A,_,hExp⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
    have hConv : ConvexOn ℝ (Ici (0 : ℝ)) ψ :=
      (AvramDividend.Classical.levy_laplace_exponent_convexOn_nonnegative A).congr fun b hb => hExp b hb
    have h0 := (hψ 0 1 le_rfl zero_lt_one).2
    have hψ0 : ψ 0 = 0 := by simpa [SpectrallyNegativeModel.toData] using h0
    let φ := Phi ψ p
    have hf : 0 < φ := hc.trans_lt hφc
    have hRoot : ψ φ = p := ((sourceUpperPassageTransformV1 Ω P D ψ hψ).1 p hp.le).1.2.1.2
    let b := c/φ
    have hb0 : 0 ≤ b := div_nonneg hc hf.le
    have hb1 : b < 1 := (div_lt_one hf).mpr hφc
    have h := hConv.2 (show (0 : ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl)
      (show φ ∈ Ici 0 from Set.mem_Ici.mpr hf.le) (show 0 ≤ 1-b by linarith) hb0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, hψ0, hRoot] at h
    have he : b*φ = c := div_mul_cancel₀ _ hf.ne'
    rw [he] at h
    exact h.trans_lt (by simpa using mul_lt_mul_of_pos_right hb1 hp)
  obtain ⟨hI,hE⟩ := positive_esscher_strip_on_complete (NullMeasurableSpace Ω P) P.completion Dc
    ψ hVc W hW x c p hx hc hp.le hψc hφc
  rw [hX] at hI hE
  exact (realIntegralDescendsFromCompletionV1 P _ hI).2.symm.trans hE
