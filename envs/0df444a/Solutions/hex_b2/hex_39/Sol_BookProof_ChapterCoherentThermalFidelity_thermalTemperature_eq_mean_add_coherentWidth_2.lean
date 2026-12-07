-- Prove2me | solution 2 for BookProof.ChapterCoherentThermalFidelity.thermalTemperature_eq_mean_add_coherentWidth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:31.412477+00:00
-- url     : https://prove2.me/submissions/1b16e0df-b623-41d9-813d-75335e7f811e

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
