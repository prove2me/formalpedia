-- Prove2me | solution 1 for Formalism.MainNotions.N.PlaceLabelTeichmuller.goodVec_labVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:35:04.445687+00:00
-- url     : https://prove2.me/submissions/df939f89-70f4-4eb9-a0ef-8617a09a9d27

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
import Theorems.hex_f8.hex_6a.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_monicOf_labVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
variable (D : D7)
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.factG'
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.neZeroG'
namespace Formalism.MainNotions.N.PlaceLabelTeichmuller
theorem _root_.solution (σ' : D.ntypes.Par) : goodVec D (labVec D σ') ↔ D.ntypes.goodPar σ' := by
  unfold goodVec
  have e : (fun k v => Formalism.CyclotomicNorms.monicOf (labVec D σ' ⟨k, v⟩)) = (fun k v => D.ntypes.labPar k σ' v) :=
    funext fun k => funext fun v => monicOf_labVec D σ' ⟨k, v⟩
  exact Iff.of_eq (congrArg D.ntypes.goodTuple e)
end Formalism.MainNotions.N.PlaceLabelTeichmuller
