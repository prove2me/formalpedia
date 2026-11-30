-- Prove2me | solution 1 for BookProof.ConvolutionCalc.cnv_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-05T17:50:21.244552+00:00
-- url     : https://prove2.me/submissions/c482c7fd-da1e-4d92-9c5e-169344c03635

-- Generated from ChapterConvolutionCalc.lean — solution of BookProof.ConvolutionCalc.cnv_finset_sum
import Mathlib
import Definitions.hex_14.hex_e3.Def_ChapterConvolutionCalc
import Theorems.hex_7f.hex_1f.Thm_BookProof_ConvolutionCalc_cnv_apply
import Definitions.hex_ee.hex_5f.Def_ChapterQgOneParticleCcEsa
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.ConvolutionCalc




open MeasureTheory
open BookProof.HermiteProductCore BookProof.QgOneParticleCc BookProof.DegSchrodinger
open BookProof.HermiteProductCore

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {ι : Type*} (s : Finset ι) {u : Vd d → ℂ} {g : ι → Vd d → ℂ}
    (hu : LocallyIntegrable u (volume : Measure (Vd d)))
    (hg : ∀ i ∈ s, Continuous (g i)) (hgc : ∀ i ∈ s, HasCompactSupport (g i)) (x : Vd d) :
    cnv u (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, cnv u (g i) x := by

  classical
  have hint : ∀ i ∈ s, Integrable (fun y => u y * g i (x - y)) (volume : Measure (Vd d)) := by
    intro i hi
    exact (hgc i hi).convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) hu (hg i hi) x
  simp only [cnv_apply]
  rw [← MeasureTheory.integral_finset_sum s hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp [Finset.mul_sum]
