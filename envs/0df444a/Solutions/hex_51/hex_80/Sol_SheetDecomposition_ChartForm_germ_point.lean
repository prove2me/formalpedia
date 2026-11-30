-- Prove2me | solution 1 for SheetDecomposition.ChartForm.germ_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:29:41.214129+00:00
-- url     : https://prove2.me/submissions/de39dd17-bb9a-4b5c-8608-b95128baf276

import Definitions.hex_e0.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsForm
import Definitions.hex_e7.hex_08.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.ChartForm
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePoints
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
set_option backward.isDefEq.respectTransparency false
namespace SheetDecomposition.ChartForm
theorem _root_.solution {V : X.Opens} (hV : IsAffineOpen V) {R : CommRingCat} [IsLocalRing R] (φ : Γ(X, V) ⟶ R)
    (h : (Spec.map φ ≫ hV.fromSpec) (IsLocalRing.closedPoint R) ∈ V) :
    X.presheaf.germ V _ h ≫ Scheme.stalkClosedPointTo (Spec.map φ ≫ hV.fromSpec) = φ := by
  rw [Scheme.stalkClosedPointTo_comp]
  erw [Scheme.Hom.germ_stalkMap_assoc hV.fromSpec V _ h]
  rw [IsAffineOpen.fromSpec_app_self, Category.assoc, TopCat.Presheaf.germ_res_assoc]
  erw [Scheme.germ_stalkClosedPointTo_Spec φ]
  exact Iso.inv_hom_id_assoc _ _
end SheetDecomposition.ChartForm
