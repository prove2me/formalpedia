-- Prove2me | solution 1 for GlobalTheory.T.keyFormulaUnitOverNormalBase_of_familyUnit_of_traits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T22:14:06.005274+00:00
-- url     : https://prove2.me/submissions/8954bb6a-5139-46d5-86bd-b0eed52722ef

import Mathlib
import Definitions.hex_7f.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyFormulaUnitOverNormalBaseOfFamilyUnitOfTraits
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_ef.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyFormulaUnitOverNormalBaseOfFamilyUnitOfTraitsStatement
import Theorems.hex_53.hex_e5.Thm_GlobalTheory_KeyEven_LocPf_keyLoc_of_famUnit_keyTrait


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ κ : Rule, FamUnit κ → KeyTrait κ → KeyLoc κ := by
  first | exact @GlobalTheory.KeyEven.LocPf.keyLoc_of_famUnit_keyTrait | exact GlobalTheory.KeyEven.LocPf.keyLoc_of_famUnit_keyTrait | (intros; apply GlobalTheory.KeyEven.LocPf.keyLoc_of_famUnit_keyTrait <;> assumption)
end _root_.GlobalTheory.T
