-- Prove2me | solution 1 for GlobalTheory.SpecialTorsion.Killed.of_dominant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:25:14.704286+00:00
-- url     : https://prove2.me/submissions/1529c0af-0ad0-4835-85a3-28cd71806aa0

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClassicalLiftOfSmooth
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_dd.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_SiegelPullbackTransfer_AdelicGL2ExtOfLocalComponents
import Definitions.hex_c0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpecialFibreTorsionEqReductions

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
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.SpecialTorsion
variable {S S' : Scheme.{0}}
namespace GlobalTheory.SpecialTorsion
namespace Killed
theorem _root_.solution {G : Over S} [GrpObj G] [IsSeparated G.hom] {n : ℕ} {Y Y' : Scheme.{0}}
    [IsReduced Y] (t : Y' ⟶ Y) [IsDominant t] {c : Y ⟶ G.left} (h : Killed G n (t ≫ c)) :
    Killed G n c := by
  refine ext_of_isDominant_of_isSeparated G.hom ?_ t ?_
  · rw [Category.assoc, Category.assoc, Over.w, Over.w]
  · simpa only [Killed, Category.assoc] using h
end Killed
end GlobalTheory.SpecialTorsion
