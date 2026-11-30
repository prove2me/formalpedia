-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieTw.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:10:37.207251+00:00
-- url     : https://prove2.me/submissions/c67ef4ac-db43-42ab-ad2d-0a1ae022aef8

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_0a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMap
import Definitions.hex_72.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptCompare
import Theorems.hex_c0.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_castPt_left
import Theorems.hex_d9.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_exists_equiv
import Theorems.hex_7a.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_ringModel_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieTw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* c.F} {β' : O' →+* c.F}
namespace GlobalTheory.CompanionTheory.Ar.LieTw
theorem _root_.solution (Y : Model Xo c β) (Y' : Model Xo c β') (g : HostAut H) (Φ : Xo.X ≅ Xo.X)
    (n : SABMap (twistSAB Xo.univ.t g) Xo.univ.t Φ.hom) {R R' : Type} [CommRing R] [CommRing R'] (ψ : R' ≃+* R)
    (x₀ : Sp R ⟶ Xo.XF c) (x₀' : Sp R' ⟶ Xo.XF c) (ξ : Sp R ⟶ Y.X) (ξ' : Sp R' ⟶ Y'.X)
    (hξ : ξ = x₀ ≫ Y.j) (hξ' : ξ' = x₀' ≫ Y'.j)
    (h1 : spMap ψ.toRingHom ≫ x₀' ≫ pullback.fst _ _ = x₀ ≫ pullback.fst _ _ ≫ Φ.hom)
    {L L' : Type} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R' L']
    (M : LieModel Y.t.G ξ L) (M' : LieModel Y'.t.G ξ' L') :
    ∃ θ : L ≃+ L', (∀ (a : R') e, θ (ψ a • e) = a • θ e) ∧ ∀ e,
      ∃ (u : Sp (DualNumber R) ⟶ Y.oF.t.G.left) (u₃ : Sp (DualNumber R') ⟶ Y'.oF.t.G.left),
        u ≫ Y.m.φ = (M.pt e).left ∧ u₃ ≫ Y'.m.φ = (M'.pt (θ e)).left ∧
        u ≫ Y.oF.t.G.hom = spMap (algebraMap R (DualNumber R)) ≫ x₀ ∧
        u₃ ≫ Y'.oF.t.G.hom = spMap (algebraMap R' (DualNumber R')) ≫ x₀' ∧
        spMap (dualMap ψ.toRingHom) ≫ u₃ ≫ Y'.m0.toSABMap.φ = u ≫ Y.m0.toSABMap.φ ≫ n.φ := by
  subst hξ hξ'
  have hY : IsGrpPullback Y.oF.t.G Y.t.G Y.j Y.m.φ := Y.m.cart
  have hY' : IsGrpPullback Y'.oF.t.G Y'.t.G Y'.j Y'.m.φ := Y'.m.cart
  have c1 := Y.m0.toSABMap.cart
  have c2 : IsGrpPullback Xo.univ.t.G Xo.univ.t.G Φ.hom n.φ := n.cart
  have c3 := Y'.m0.toSABMap.cart
  let N := LieMove.pullModel hY M
  let N1 := LieMove.pushModel c1 N
  let N2 := LieMove.pushModel c2 N1
  have hz : (x₀ ≫ pullback.fst _ _) ≫ Φ.hom = (spMap ψ.toRingHom ≫ x₀') ≫ pullback.fst _ _ := by
    rw [Category.assoc, Category.assoc, h1]
  let N2' := castPt hz N2
  let N3 := LieMove.pullModel c3 N2'
  letI : Module R' L := Module.compHom L ψ.toRingHom
  let N4 := ringModel ψ x₀' (fun _ _ => rfl) N3
  let N5 := LieMove.pushModel hY' N4
  obtain ⟨θ, hθ, hp⟩ := exists_equiv N5 M'
  refine ⟨θ, fun a e => hθ a e, fun e => ⟨(N.pt e).left, (N4.pt e).left, LieMove.liftEps_left hY _, ?_, Over.w (N.pt e),
    Over.w (N4.pt e), ?_⟩⟩
  · rw [hp]
    rfl
  · have e2 : spMap (dualMap ψ.toRingHom) ≫ (N4.pt e).left = (N3.pt e).left := ringModel_left ψ x₀' _ N3 e
    rw [← Category.assoc, e2]
    have e1 : (N3.pt e).left ≫ Y'.m0.toSABMap.φ = (N2'.pt e).left := LieMove.liftEps_left c3 _
    rw [e1, castPt_left]
    rfl
end GlobalTheory.CompanionTheory.Ar.LieTw
