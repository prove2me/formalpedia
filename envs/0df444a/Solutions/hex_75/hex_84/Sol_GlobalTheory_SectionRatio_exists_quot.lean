-- Prove2me | solution 1 for GlobalTheory.SectionRatio.exists_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:12:05.200856+00:00
-- url     : https://prove2.me/submissions/79b25403-e785-44e3-907a-36a10d975c9e

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MemBasicOpenIffGs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SectionRatio
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
namespace GlobalTheory.SectionRatio
theorem _root_.solution {Y : Scheme.{0}} {U : Y.Opens} (a b : Γ(Y, U)) :
    ∃ q : Γ(Y, Y.basicOpen b), ∀ y ∈ Y.basicOpen b,
      gs (𝟙 Y) y _ q * gs (𝟙 Y) y U b = gs (𝟙 Y) y U a := by
  have hD : Y.basicOpen b ≤ U := Y.basicOpen_le b
  have hu : IsUnit ((Y.presheaf.map (homOfLE hD).op).hom b) := Y.toRingedSpace.isUnit_res_basicOpen b
  obtain ⟨w, hw⟩ := hu
  refine ⟨(Y.presheaf.map (homOfLE hD).op).hom a * ↑w⁻¹, fun y hy => ?_⟩
  have key : ((Y.presheaf.map (homOfLE hD).op).hom a * ↑w⁻¹) * (Y.presheaf.map (homOfLE hD).op).hom b =
      (Y.presheaf.map (homOfLE hD).op).hom a := by
    have hw' : (Y.presheaf.map (homOfLE hD).op).hom b = ↑w := hw.symm
    rw [hw', _root_.mul_assoc, Units.inv_mul, _root_.mul_one]
  rw [← gs_res (𝟙 Y) y hD hy b, ← gs_mul (𝟙 Y) y _ hy, key, gs_res (𝟙 Y) y hD hy a]
end GlobalTheory.SectionRatio
