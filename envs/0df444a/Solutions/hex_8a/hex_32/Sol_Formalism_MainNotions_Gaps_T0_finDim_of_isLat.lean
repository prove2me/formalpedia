-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.finDim_of_isLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:16:56.298634+00:00
-- url     : https://prove2.me/submissions/c7663d68-2cb1-4110-88e2-10ece9c7c4bb

import Definitions.hex_76.hex_56.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SUnitsEulerDifference
import Definitions.hex_53.hex_d9.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LocalStepClosed
import Definitions.hex_7d.hex_54.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LocalStepDescent
import Definitions.hex_52.hex_d8.Def_Formalism_LogFactorialIndices_LogProductFormula
import Definitions.hex_a9.hex_ae.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_QlenEqZeroOfLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
namespace Formalism.MainNotions.Gaps.T0
theorem _root_.solution {O K V : Type} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module K V]
    [Module O V] [IsScalarTower O K V] (M : Submodule O V) (h : Formalism.LatticeIndexTer.IsLat O K V M) :
    FiniteDimensional K V := by
  obtain ⟨S, hS⟩ := h.1
  refine ⟨⟨S, ?_⟩⟩
  rw [← h.2, ← hS, Submodule.span_span_of_tower]
end Formalism.MainNotions.Gaps.T0
