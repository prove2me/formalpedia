-- Prove2me | solution 1 for BookProof.ChapterWignerOrbitClassification.SameOrbit.trans
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T11:51:43.252061+00:00
-- url     : https://prove2.me/submissions/829a98d5-059d-49d9-9549-17b62886b8d6

-- Generated from ChapterWignerOrbitClassification.lean — solution of BookProof.ChapterWignerOrbitClassification.SameOrbit.trans
import Mathlib
import Definitions.hex_35.hex_54.Def_ChapterWignerOrbitClassification
import Theorems.hex_a0.hex_ab.Thm_BookProof_ChapterWignerLittleGroup_act_mul
import Definitions.hex_41.hex_20.Def_ChapterWignerLittleGroupOrbits
import Definitions.hex_45.hex_38.Def_ChapterWignerLittleGroup
open BookProof.ChapterWignerOrbitClassification



open Matrix Complex


open BookProof.ChapterWignerLittleGroup BookProof.ChapterWignerLittleGroupOrbits

set_option maxHeartbeats 1000000 in
theorem solution {p q r : Fin 4 → ℝ} (h₁ : SameOrbit p q) (h₂ : SameOrbit q r) :
    SameOrbit p r := by

  obtain ⟨A, hA, ha⟩ := h₁
  obtain ⟨B, hB, hb⟩ := h₂
  exact ⟨B * A, by rw [Matrix.det_mul, hA, hB]; ring, by rw [act_mul, ha, hb]⟩
