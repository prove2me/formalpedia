-- Prove2me | solution 3 for QEC.Coding.BDL26RandomPerturbation.geometricEventOrder_priority
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:26:51.866881+00:00
-- url     : https://prove2.me/submissions/b139ee9c-1d0a-4e60-818c-a9e0e8d26491

import Definitions.hex_8e.hex_e3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_EventEncoding
import Definitions.hex_79.hex_30.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_EventPriority
import Definitions.hex_70.hex_59.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FullEventQuery
import Definitions.hex_93.hex_91.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_GoodAssignments
import Definitions.hex_8e.hex_e8.Def_QEC_Coding_ProbabilisticConstruction_Resampling_Termination
import Definitions.hex_fc.hex_e7.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_Execution
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RandomPerturbation
open BDL26FiniteTannerSquare BDL26BoundedValence BDL26ReplacementEmbedding
open QEC.Coding.ProbabilisticConstruction
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open MeasureTheory
theorem solution (P : TannerSquarePresentation) (J : Vertex P → Space)
    (r : ℝ) (e f : Event P J r) :
    (geometricEventOrder P J r).toLE.le e f ↔ eventPriorityLE P J r e f := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold geometricEventOrder; try unfold toLE.le; try unfold eventPriorityLE; first | tauto | simp_all | grind | aesop)
