-- Prove2me | solution 1 for GlobalTheory.T.testCart_of_specialFibre_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T00:05:58.592687+00:00
-- url     : https://prove2.me/submissions/37e38105-c6bb-488f-ba4f-eba3ef5e6f58

import Mathlib
import Definitions.hex_bc.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestCartOfSpecialFibreSurjective
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_78.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestCartOfSpecialFibreSurjectiveStatement
import Theorems.hex_09.hex_72.Thm_GlobalTheory_ZJ_Core_testCart_of_fib


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ C : Core, C.Fib → SmoothOfRelativeDimension C.g C.GG.hom → C.TestCart := by
  first | exact @GlobalTheory.ZJ.Core.testCart_of_fib | exact GlobalTheory.ZJ.Core.testCart_of_fib | (intros; apply GlobalTheory.ZJ.Core.testCart_of_fib <;> assumption)
end _root_.GlobalTheory.T
