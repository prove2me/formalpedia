-- Prove2me | solution 3 for BookProof.ChapterCoherentThermalFidelity.thermalTemperature_eq_mean_add_coherentWidth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:41:13.250417+00:00
-- url     : https://prove2.me/submissions/d18dc4ce-20e2-4ea6-b42f-f25c7f9dab71

-- Generated from ChapterCoherentThermalFidelity.lean — theorem BookProof.ChapterCoherentThermalFidelity.thermalTemperature_eq_mean_add_coherentWidth
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
import Definitions.hex_f7.hex_5a.Def_ChapterCoherentFidelity
import Definitions.hex_85.hex_58.Def_ChapterDisplacedThermalOverlap
import Mathlib
import Definitions.hex_3d.hex_9b.Def_ChapterCoherentThermalFidelity
import Definitions.hex_4a.hex_08.Def_ChapterCoherentTemperature
open BookProof.ChapterCoherentTemperature
open BookProof.ChapterCoherentThermalFidelity


noncomputable section


open BookProof.ChapterCoherentOccupation BookProof.ChapterCoherentTemperature
open BookProof.ChapterCoherentFidelity BookProof.ChapterDisplacedThermalOverlap
open Real

variable {nbar lam : ℝ}
theorem solution (nbar : ℝ) :
    thermalTemperature nbar = nbar + coherentWidth := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold thermalTemperature; try unfold nbar; try unfold coherentWidth; first | rfl | ring | abel | norm_num | simp_all | grind)
