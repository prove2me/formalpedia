-- Prove2me | solution 1 for GlobalTheory.PointInterp.mem_nonzeroLocus_of_prodSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:27:27.004801+00:00
-- url     : https://prove2.me/submissions/cee6a140-05a1-4652-955d-4d53be866a37

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_d8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemNonzeroLocusIffMemBasicOpenChart
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusProdSec
import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSymmetricInterpolating
import Theorems.hex_4a.hex_b4.Thm_GlobalTheory_mem_basicOpen_finset_prod_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.PointInterp
variable {k : Type} [Field k] {X Y : Scheme.{0}}
namespace GlobalTheory.PointInterp
theorem _root_.solution (L : LB X) {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (t : K → L.Sec)
    (y : Y) (h : y ∈ nonzeroLocus (BoxSection.prodSec L φ t)) (i : K) : φ i y ∈ nonzeroLocus (t i) := by
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.1 h
  have hy : y ∈ LB.wchart L φ l := Y.basicOpen_le _ hl
  have h₁ := (mem_basicOpen_finset_prod_iff _ Finset.univ hy).1 hl i (Finset.mem_univ i)
  exact TopologicalSpace.Opens.mem_iSup.2
    ⟨l i, ((Scheme.basicOpen_appLE (φ i) _ _ (LB.wchart_le L φ l i) _).le h₁).2⟩
end GlobalTheory.PointInterp
