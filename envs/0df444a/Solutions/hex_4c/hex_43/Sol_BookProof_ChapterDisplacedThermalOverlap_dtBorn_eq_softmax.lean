-- Prove2me | solution 1 for BookProof.ChapterDisplacedThermalOverlap.dtBorn_eq_softmax
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T06:04:17.349897+00:00
-- url     : https://prove2.me/submissions/86d4757e-e84d-4e68-b195-46f9574bf075

-- Generated from ChapterDisplacedThermalOverlap.lean — solution of BookProof.ChapterDisplacedThermalOverlap.dtBorn_eq_softmax
import Mathlib
import Definitions.hex_85.hex_58.Def_ChapterDisplacedThermalOverlap
import Theorems.hex_26.hex_d7.Thm_BookProof_ChapterDisplacedThermalOverlap_dtOverlap_eq
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterDisplacedThermalOverlap



noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

set_option maxHeartbeats 1000000 in
theorem solution {m : ℕ} (nbar : ℝ≥0) (q : ℝ) (k : Fin m → ℝ) (j : Fin m) :
    dtBorn nbar q k j
      = BookProof.ChapterSoftmaxSharpness.scoreSoftmax (inverseTemperature nbar)
          (fun l => -(q - k l) ^ 2) j := by

  have hc : (0 : ℝ) < Real.sqrt (4 * π * ((nbar : ℝ) + 1 / 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hval : ∀ l : Fin m, dtOverlap nbar q (k l)
      = (Real.sqrt (4 * π * ((nbar : ℝ) + 1 / 2)))⁻¹
        * Real.exp (inverseTemperature nbar * (-(q - k l) ^ 2)) := by
    intro l
    rw [dtOverlap_eq, inverseTemperature, div_eq_inv_mul]
    congr 2
    field_simp
  simp only [dtBorn, BookProof.ChapterSoftmaxSharpness.scoreSoftmax, hval]
  rw [← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (by positivity)]
