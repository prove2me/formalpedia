-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.aut_isHCParam_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:18:16.513155+00:00
-- url     : https://prove2.me/submissions/ca02510c-0225-465f-8f6d-a6696fa6c7e3

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Theorems.hex_b4.hex_2c.Thm_Formalism_MainNotions_S_Inh_aut_rhoC_allPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open MeasureTheory NumberField Matrix Finset IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] unitary_points_rank_zero_subsingleton
attribute [local instance] aut_compact_allPos
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (n : ℕ) : Formalism.QuantumDeterminants.IsHCParam (Formalism.REAL.rhoC (allPos n)) := by
  have e : Formalism.REAL.rhoC (allPos n) = fun a : Fin n => ((n : ℝ) - 1) / 2 - (a : ℕ) :=
    funext (aut_rhoC_allPos n)
  rw [e]
  refine ⟨fun a b hab => ?_, fun a => ⟨-((a : ℕ) : ℤ), by push_cast; ring⟩⟩
  have h1 : (a : ℕ) < (b : ℕ) := hab
  have h2 : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast h1
  show ((n : ℝ) - 1) / 2 - ((b : ℕ) : ℝ) < ((n : ℝ) - 1) / 2 - ((a : ℕ) : ℝ)
  linarith
end Formalism.MainNotions.S.Inh
