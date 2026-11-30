-- Prove2me | solution 1 for GlobalTheory.T.smoothOfRelativeDimension_groupScheme_of_tests
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:00.322254+00:00
-- url     : https://prove2.me/submissions/9540a557-36e9-4d1a-95a8-175d626f7c8b

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SmoothOfRelativeDimensionGroupSchemeOfTests
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_76.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SmoothOfRelativeDimensionGroupSchemeOfTestsStatement
import Theorems.hex_3c.hex_5b.Thm_GlobalTheory_ZJ_Core_smoothOfRelativeDimension_of_hasTests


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
theorem _root_.solution : ∀ C : Core, C.HasTests → C.Fib → SmoothOfRelativeDimension C.g C.GG.hom := by
  first | exact @GlobalTheory.ZJ.Core.smoothOfRelativeDimension_of_hasTests | exact GlobalTheory.ZJ.Core.smoothOfRelativeDimension_of_hasTests | (intros; apply GlobalTheory.ZJ.Core.smoothOfRelativeDimension_of_hasTests <;> assumption)
end _root_.GlobalTheory.T
