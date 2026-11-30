-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.wach_exponent_bound_of_kills
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:29:48.909059+00:00
-- url     : https://prove2.me/submissions/16a74f2a-73c3-4a24-b740-325cf26ea266

import Mathlib
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ef.hex_80.Def_Formalism_LagrangeIdealLifts_Statement
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Theorems.hex_2c.hex_29.Thm_Formalism_MainNotions_LiftingTheory_coreWS_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (hX : WachKillsQuotients D HW F) (h2 : WachExponentRecursionAll D HW F) : WachExponentUpperBound D HW F :=
  fun l _ K s LL h => coreWS_of _ (hX l K s LL h) (h2 l K s LL h)
end Formalism.MainNotions.LiftingTheory
