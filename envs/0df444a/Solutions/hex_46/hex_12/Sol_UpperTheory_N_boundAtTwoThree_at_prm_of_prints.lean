-- Prove2me | solution 1 for UpperTheory.N.boundAtTwoThree_at_prm_of_prints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T08:29:26.757162+00:00
-- url     : https://prove2.me/submissions/a65dcb74-a28e-423f-9009-030a9b9d92ec

import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicArithmetic_ResidueCharacters_FamilyBoundAtTwoThreeOfLocalBounds
import Definitions.hex_5c.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowTwo
import Definitions.hex_83.hex_5a.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowThree
import Definitions.hex_d7.hex_54.Def_Development_AutomorphicArithmetic_ResidueCharacters_ThreeHost
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_7d.hex_1c.Def_Development_AutomorphicArithmetic_ResidueCharacters_ClosedOfAll
import Theorems.hex_d1.hex_fa.Thm_UpperTheory_N_boundAtTwoThree_family_of_prints
import Theorems.hex_40.hex_08.Thm_UpperTheory_N_rowN_of_all
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open UpperTheory UpperTheory.N
namespace UpperTheory.N
theorem _root_.solution (hP : Hypotheses₂) {hL : GlobalTheory.Published.LocalLanglandsGL} (p : GlobalTheory.Mem.Top.Bl.Prm hL) :
    GlobalTheory.Fc.RL.At p (fun Q L => GlobalTheory.Fc.R1.PredicateAtBundlePoints Q L fun 𝒞 => Closed 𝒞 fun Fm _ => BoundAtTwoAndThreeForFamily Fm) :=
  rowN_of_all (fun Fm => boundAtTwoThree_family_of_prints hP Fm) p
end UpperTheory.N
