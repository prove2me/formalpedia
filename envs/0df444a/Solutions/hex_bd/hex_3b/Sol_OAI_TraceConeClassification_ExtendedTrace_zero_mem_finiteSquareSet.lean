-- Prove2me | solution 1 for OAI.TraceConeClassification.ExtendedTrace.zero_mem_finiteSquareSet
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T14:25:46.830054+00:00
-- url     : https://prove2.me/submissions/e9a94800-108d-4d4f-9b33-997dca9c3e6a

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_a5.hex_ba.Def_TraceIdealTransportSupport

set_option autoImplicit false

namespace OAI

noncomputable section
open Filter Topology
open scoped NNReal ENNReal

namespace TraceConeClassification

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ExtendedTrace

variable (τ : ExtendedTrace A)

lemma zero_mem_finiteSquareSet_oai : (0 : A) ∈ τ.finiteSquareSet := by
  simpa [finiteSquareSet, Positive.starMul, Positive.zero] using
    (τ.map_zero ▸ ENNReal.zero_lt_top : τ Positive.zero < ∞)

end ExtendedTrace

end TraceConeClassification
end
end OAI

theorem solution : type_of% @OAI.TraceConeClassification.ExtendedTrace.zero_mem_finiteSquareSet_oai := @OAI.TraceConeClassification.ExtendedTrace.zero_mem_finiteSquareSet_oai
