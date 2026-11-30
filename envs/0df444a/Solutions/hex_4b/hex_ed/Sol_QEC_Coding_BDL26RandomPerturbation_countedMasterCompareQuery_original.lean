-- Prove2me | solution 1 for QEC.Coding.BDL26RandomPerturbation.countedMasterCompareQuery_original
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T01:07:49.288854+00:00
-- url     : https://prove2.me/submissions/ad7f76bd-e26f-45da-b283-5d3bdd9e71ce

import Definitions.hex_6b.hex_40.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_JointExecution
import Definitions.hex_7f.hex_d2.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ActualExecutionCost
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Definitions.hex_93.hex_20.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountedCostMeasurability

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RandomPerturbation
open BDL26FiniteTannerSquare
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open MeasureTheory
open scoped ENNReal
namespace QEC.Coding.BDL26RandomPerturbation
theorem _root_.solution (P : TannerSquarePresentation)
    (J : Vertex P → Space) (r : ℝ) (e f : Event P J r) :
    countedMasterCompareQuery P (eventToMaster P J r e) (eventToMaster P J r f) =
      eventCompareQuery P J r e f := rfl
end QEC.Coding.BDL26RandomPerturbation
