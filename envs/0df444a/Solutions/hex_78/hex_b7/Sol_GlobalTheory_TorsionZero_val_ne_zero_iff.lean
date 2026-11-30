-- Prove2me | solution 1 for GlobalTheory.TorsionZero.val_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:02:46.73305+00:00
-- url     : https://prove2.me/submissions/10c7e7f3-e881-457c-9881-bd33283d08e5

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_NonemptyGradedAlgebraSubGrading
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.TorsionZero
variable {K : Type} [Field K] {X : Scheme.{0}}
namespace GlobalTheory.TorsionZero
theorem _root_.solution (z : Sp K ⟶ X) (U : X.Opens) (h : ⊤ ≤ z ⁻¹ᵁ U) (f : Γ(X, U)) :
    val z U h f ≠ 0 ↔ ⊤ ≤ z ⁻¹ᵁ X.basicOpen f := by
  have h1 : (Sp K).basicOpen ((z.appLE U ⊤ h).hom f) = ⊤ ⊓ z ⁻¹ᵁ X.basicOpen f :=
    Scheme.basicOpen_appLE z ⊤ U h f
  rw [top_inf_eq] at h1
  rw [← h1, ← isUnit_iff_ne_zero]
  have h2 : IsUnit (val z U h f) ↔ IsUnit ((z.appLE U ⊤ h).hom f) :=
    isUnit_map_iff (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv _
  rw [h2]
  exact ⟨fun hu => ((Sp K).basicOpen_of_isUnit hu).ge, fun hu =>
    (Sp K).toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => ((Sp K).mem_basicOpen _ y hy).1 (hu hy)⟩
end GlobalTheory.TorsionZero
