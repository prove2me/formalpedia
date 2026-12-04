-- Prove2me | solution 1 for Formalism.IndefR.Fin.HCount.redM_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:06:23.579249+00:00
-- url     : https://prove2.me/submissions/08074a2b-9834-418b-85ea-faa0f54312bd

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
import Theorems.hex_41.hex_8c.Thm_Formalism_IndefR_Fin_HCount_redM_map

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
namespace Formalism.IndefR.Fin.HCount
theorem _root_.solution {n : Type*} [DecidableEq n] : redM O (1 : Matrix n n L) = 1 := by
  have : (1 : Matrix n n L) = (1 : Matrix n n O).map O.subtype := (Matrix.map_one _ (map_zero _) (map_one _)).symm
  rw [this, redM_map, Matrix.map_one _ (map_zero _) (map_one _)]
end Formalism.IndefR.Fin.HCount
