-- Prove2me | solution 2 for Formalism.IndefR.Fin.HCount.prodEquivOfIsCompl_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:13:03.057542+00:00
-- url     : https://prove2.me/submissions/55053f08-7ff5-4826-8105-b5addd645182

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.HCount
variable {L : Type} [Field L] (O : Subring L)
variable [IsDiscreteValuationRing O]
theorem solution {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (W C : Submodule K V)
    (h : IsCompl W C) (y : W) : W.prodEquivOfIsCompl C h (y, 0) = y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
