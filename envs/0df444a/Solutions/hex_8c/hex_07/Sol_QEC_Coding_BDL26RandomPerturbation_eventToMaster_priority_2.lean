-- Prove2me | solution 2 for QEC.Coding.BDL26RandomPerturbation.eventToMaster_priority
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:19:47.146615+00:00
-- url     : https://prove2.me/submissions/382eb900-ec06-4817-8b2f-a31038233811

import Definitions.hex_fc.hex_e7.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_Execution
import Definitions.hex_68.hex_f3.Def_QEC_Coding_ProbabilisticConstruction_Resampling_ParameterizedExecution
import Definitions.hex_cd.hex_ff.Def_QEC_Coding_ProbabilisticConstruction_SphericalCap_JointTriangleHit
import Definitions.hex_6b.hex_40.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_JointExecution
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RandomPerturbation
open Classical BDL26FiniteTannerSquare BDL26ReplacementEmbedding
open QEC.Coding.ProbabilisticConstruction
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open MeasureTheory
theorem solution (P : TannerSquarePresentation) (J : Vertex P → Space)
    (r : ℝ) (e f : Event P J r) :
    eventToMaster P J r e ≤ eventToMaster P J r f ↔ e ≤ f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
