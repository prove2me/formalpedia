-- Prove2me | solution 1 for GlobalTheory.TorsionZero.val_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:02:51.311966+00:00
-- url     : https://prove2.me/submissions/f948d361-2180-4b33-8a15-21eebf360a1d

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
theorem _root_.solution (p : X ⟶ Sp K) (z : Sp K ⟶ X) (hz : z ≫ p = 𝟙 _) (U : X.Opens) (h : ⊤ ≤ z ⁻¹ᵁ U)
    (a : K) : val z U h (constFn p U a) = a := by
  have hU : U ≤ p ⁻¹ᵁ ⊤ := le_top
  have h1 : p.appLE ⊤ U hU ≫ z.appLE U ⊤ h = 𝟙 _ := by
    rw [Scheme.Hom.appLE_comp_appLE]
    have : ∀ (q : Sp K ⟶ Sp K) (_ : q = 𝟙 _) e, q.appLE ⊤ ⊤ e = 𝟙 _ := by
      rintro _ rfl e
      simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]
      exact (Sp K).presheaf.map_id _
    exact this _ hz _
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appLE ⊤ U hU ≫
      z.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom = 𝟙 _ := by
    rw [← Category.assoc (p.appLE _ _ _), h1, Category.id_comp, Iso.inv_hom_id]
  exact congrArg (fun q => q.hom a) h2
end GlobalTheory.TorsionZero
