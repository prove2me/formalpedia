-- Prove2me | solution 3 for BookProof.ChapterMAPNull.map_point_measure_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:36:58.151337+00:00
-- url     : https://prove2.me/submissions/da9083de-1676-4943-b5ac-87ea4cfe9c69

-- Generated from ChapterMAPNull.lean — theorem BookProof.ChapterMAPNull.map_point_measure_zero
import Mathlib
import Definitions.hex_1e.hex_61.Def_ChapterMAPNull
open BookProof.ChapterMAPNull


open MeasureTheory


variable {α : Type*} [MeasurableSpace α]
theorem solution (μ : Measure α) [NullSingletonClass μ] (mapPoint : α) :
    μ {mapPoint} = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold mapPoint; first | rfl | simp_all | ring | omega | grind | aesop)
