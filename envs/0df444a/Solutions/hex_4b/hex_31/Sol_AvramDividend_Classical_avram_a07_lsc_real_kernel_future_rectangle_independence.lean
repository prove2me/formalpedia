-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_lsc_real_kernel_future_rectangle_independence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:22:26.143927+00:00
-- url     : https://prove2.me/submissions/b3d0c004-a795-4294-9cf4-a26728db6bb8

import Theorems.hex_c8.hex_fa.Thm_AvramDividend_Classical_avram_ja18h_original_future_path_indep_rightcont
import Theorems.hex_d9.hex_b9.Thm_AvramDividend_Classical_avram_wave7_01_original_intrinsic_marked_future_extractor_and_levy_rate
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section

open AvramDividend.Classical
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (κ : Kernel Ω (ℝ × ℝ))
    (hκ : ∀ (s t : ℝ≥0) (B : Set ℝ), MeasurableSet B → ∀ ω,
        κ ω (Ioc (s : ℝ) (t : ℝ) ×ˢ B) =
          ((Measure.count.restrict {u : ℝ≥0 |
            0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
            (fun u : ℝ≥0 => (u, X.X u ω -
              Function.leftLim (fun v : ℝ≥0 => X.X v ω) u))) (Ioc s t ×ˢ B))
    (s : ℝ≥0) :
    Indep (𝓕.rightCont s)
      (⨆ t : ℝ≥0, ⨆ (_ : s ≤ t), ⨆ B : Set ℝ, ⨆ (_ : MeasurableSet B),
        MeasurableSpace.comap (fun ω => κ ω (Ioc (s : ℝ) (t : ℝ) ×ˢ B))
          inferInstance) P := by
  let F : Ω → ℝ≥0 → ℝ := fun ω u => X.X (s+u) ω - X.X s ω
  have hind : Indep (𝓕.rightCont s) (MeasurableSpace.comap F inferInstance) P :=
    avram_ja18h_original_future_path_indep_rightcont X s
  apply indep_of_indep_of_le_right hind
  refine iSup_le fun t => iSup_le fun ht => iSup_le fun B => iSup_le fun hB => ?_
  obtain ⟨G,hG,hEq,_⟩ :=
    avram_wave7_01_original_intrinsic_marked_future_extractor_and_levy_rate X s t ht B hB
  have hFm : Measurable[MeasurableSpace.comap F inferInstance] F :=
    Measurable.of_comap_le le_rfl
  have hGm : Measurable[MeasurableSpace.comap F inferInstance]
      (fun ω => κ ω (Ioc (s : ℝ) (t : ℝ) ×ˢ B)) := by
    have hh : (fun ω => κ ω (Ioc (s : ℝ) (t : ℝ) ×ˢ B)) = G ∘ F := by
      funext ω
      exact (hκ s t B hB ω).trans (hEq ω)
    rw [hh]
    exact hG.comp hFm
  exact Measurable.comap_le hGm
