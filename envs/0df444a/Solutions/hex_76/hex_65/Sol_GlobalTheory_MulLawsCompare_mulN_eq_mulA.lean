-- Prove2me | solution 1 for GlobalTheory.MulLawsCompare.mulN_eq_mulA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:33:48.00313+00:00
-- url     : https://prove2.me/submissions/a487b67c-3a99-4a00-a8da-3291687d99e6

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c4.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_MultiplicationEtaleTorsion
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_e7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NatCastNeZeroOfIsUnit
import Theorems.hex_c1.hex_91.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MultiplicationEtaleTorsion_comp_mulN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MulLawsCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationEtaleTorsion
variable {S : Scheme.{0}}
namespace GlobalTheory.MulLawsCompare
theorem _root_.solution (A : Over S) [GrpObj A] (n : ℕ) : mulN A n = mulA A n := by
  rw [mulA, ← comp_mulN, Category.id_comp]
end GlobalTheory.MulLawsCompare
