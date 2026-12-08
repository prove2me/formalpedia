-- Prove2me | solution 3 for BookProof.NsScalarFourier.nsScalarFourier_norm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:59:23.704863+00:00
-- url     : https://prove2.me/submissions/24be34cf-443b-470d-9b6f-59356c6b774e

-- Generated from ChapterNsScalarFourier.lean — theorem BookProof.NsScalarFourier.nsScalarFourier_norm
import Definitions.hex_85.hex_d2.Def_ChapterNsPartialFourier
import Definitions.hex_97.hex_c0.Def_ChapterNsScalarVectorCurry
import Mathlib
import Definitions.hex_ee.hex_ae.Def_ChapterNsScalarFourier
open BookProof.NsScalarFourier


open MeasureTheory


open BookProof.NsPartialFourier BookProof.NsScalarVectorCurry

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

variable (V W) in
theorem solution (g : Lp ℂ 2 ((volume : Measure V).prod (volume : Measure W))) :
    ‖nsScalarFourier V W g‖ = ‖g‖ := by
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
  | (try unfold nsScalarFourier; first | rfl | ring | abel | norm_num | simp_all | grind)
