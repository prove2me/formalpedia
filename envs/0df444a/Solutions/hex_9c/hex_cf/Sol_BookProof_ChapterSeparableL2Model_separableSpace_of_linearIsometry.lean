-- Prove2me | solution 1 for BookProof.ChapterSeparableL2Model.separableSpace_of_linearIsometry
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-06T12:27:21.909732+00:00
-- url     : https://prove2.me/submissions/1b312018-dccd-465e-a72d-34f6baff35e2

-- Generated from ChapterSeparableL2Model.lean — solution of BookProof.ChapterSeparableL2Model.separableSpace_of_linearIsometry
import Mathlib
import Definitions.hex_f7.hex_30.Def_ChapterSeparableL2Model
import Definitions.hex_fe.hex_56.Def_ChapterAbelianGelfandModel
import Definitions.hex_87.hex_f3.Def_ChapterAbelianCyclicModel
import Definitions.hex_e7.hex_00.Def_ChapterAbelianDirectSum
import Definitions.hex_8c.hex_4d.Def_ChapterLinftyMultiplication
import Definitions.hex_ca.hex_38.Def_ChapterStandardBorelClassification
open BookProof.ChapterSeparableL2Model



universe u

noncomputable section

open MeasureTheory TopologicalSpace


open BookProof.ChapterAbelianGelfandModel BookProof.ChapterAbelianCyclicModel
open BookProof.ChapterAbelianDirectSum BookProof.ChapterLinftyMultiplication
open BookProof.ChapterStandardBorelClassification

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
  [BorelSpace Y] (mu : Measure Y) [IsFiniteMeasure mu] [mu.WeaklyRegular]
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] (D : Set C(Y, ℂ)) [Countable D]
variable {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
  [BorelSpace Y] (mu : Measure Y) [IsProbabilityMeasure mu] [mu.WeaklyRegular]
variable {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
  [BorelSpace Y]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1000000 in

theorem solution [SeparableSpace H] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E →ₗᵢ[ℂ] H) : SeparableSpace E := by
  haveI : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  haveI := (V.isometry.isEmbedding).secondCountableTopology
  infer_instance
