-- Prove2me | solution 1 for GlobalTheory.T.exists_finite_splitTorusExtension_of_torusExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:42:02.139495+00:00
-- url     : https://prove2.me/submissions/c4294c8b-9d50-443c-a951-ba0df325012d

import Mathlib
import Definitions.hex_3d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteSplitTorusExtensionOfTorusExtension
import Definitions.hex_fd.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_GenericFiberGluing_SemistableCompleteSplit
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteSplitTorusExtensionOfTorusExtensionStatement
import Theorems.hex_7a.hex_78.Thm_GlobalTheory_SS_exists_finite_torusExtension_of_torusExt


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (G : Over (Spec (CommRingCat.of k))) [GrpObj G], Nonempty (TorusExt G) → ∃ (k' : Type) (_ : Field k') (_ : Algebra k k') (_ : FiniteDimensional k k'), Nonempty (TorusExtension (fieldBaseChange k k' G)) := by
  first | exact @GlobalTheory.SS.exists_finite_torusExtension_of_torusExt | exact GlobalTheory.SS.exists_finite_torusExtension_of_torusExt | (intros; apply GlobalTheory.SS.exists_finite_torusExtension_of_torusExt <;> assumption)
end _root_.GlobalTheory.T
