-- Prove2me | solution 1 for BookProof.ChapterSpectralDirectSum.orthogonalFamily_cyclicEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-19T05:44:09.446774+00:00
-- url     : https://prove2.me/submissions/848413ae-8e30-4c6e-be6f-0b441bd76ffe

-- Generated from ChapterSpectralDirectSum.lean — solution of BookProof.ChapterSpectralDirectSum.orthogonalFamily_cyclicEmbedding
import Mathlib
import Definitions.hex_ee.hex_6e.Def_ChapterSpectralDirectSum
import Theorems.hex_6c.hex_69.Thm_BookProof_ChapterSpectralDirectSum_mem_cyclicSubspace_cyclicEmbedding
import Theorems.hex_a5.hex_58.Thm_BookProof_ChapterSpectralDirectSum_inner_eq_zero_of_le_orthogonal
import Definitions.hex_fe.hex_56.Def_ChapterAbelianGelfandModel
import Definitions.hex_88.hex_1b.Def_ChapterSpectralMultiplication
import Definitions.hex_59.hex_78.Def_ChapterCyclicDecomposition
import Definitions.hex_12.hex_00.Def_ChapterCyclicDirectSum
open BookProof.ChapterSpectralDirectSum



noncomputable section

open MeasureTheory Complex


open BookProof.ChapterAbelianGelfandModel BookProof.ChapterSpectralMultiplication
open BookProof.ChapterCyclicDecomposition BookProof.ChapterCyclicDirectSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H) (hT : IsStarNormal T) (xi : H)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H) (hT : IsStarNormal T) (xi : H)

set_option maxHeartbeats 1000000 in
theorem solution {S : Set H} (hS : OrthogonalCyclicFamily T hT S) :
    OrthogonalFamily ℂ (fun x : S => Lp ℂ 2 (spectralMeasure T hT (x : H)))
      (fun x : S => cyclicEmbedding T hT (x : H)) := by

  intro x y hxy u v
  have hle := hS.2 (x : H) x.2 (y : H) y.2 (Subtype.coe_injective.ne hxy)
  exact inner_eq_zero_of_le_orthogonal hle
    (mem_cyclicSubspace_cyclicEmbedding T hT (x : H) u)
    (mem_cyclicSubspace_cyclicEmbedding T hT (y : H) v)
