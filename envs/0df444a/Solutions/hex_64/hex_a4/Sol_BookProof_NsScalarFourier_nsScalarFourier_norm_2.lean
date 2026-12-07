-- Prove2me | solution 2 for BookProof.NsScalarFourier.nsScalarFourier_norm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:06:12.091485+00:00
-- url     : https://prove2.me/submissions/a3b9f141-3245-4504-8ba3-f4c9ab861c62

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
