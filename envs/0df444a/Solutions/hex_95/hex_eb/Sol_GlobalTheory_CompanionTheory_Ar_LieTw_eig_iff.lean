-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieTw.eig_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:24:54.97321+00:00
-- url     : https://prove2.me/submissions/aadbdc23-548d-4756-9f05-1b79e36a62d5

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_0a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMap
import Definitions.hex_72.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptCompare
import Theorems.hex_17.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_sp_dual_cancel
import Theorems.hex_74.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_cart_eig
import Theorems.hex_94.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_eps_base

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
    (x₀ : Sp R ⟶ Xo.XF c) (x₀' : Sp R' ⟶ Xo.XF c)
    (u : Sp (DualNumber R) ⟶ Y.oF.t.G.left) (u₃ : Sp (DualNumber R') ⟶ Y'.oF.t.G.left)
    (hu : u ≫ Y.oF.t.G.hom = spMap (algebraMap R (DualNumber R)) ≫ x₀)
    (hu₃ : u₃ ≫ Y'.oF.t.G.hom = spMap (algebraMap R' (DualNumber R')) ≫ x₀')
    (hc : spMap (dualMap ψ.toRingHom) ≫ u₃ ≫ Y'.m0.toSABMap.φ = u ≫ Y.m0.toSABMap.φ ≫ n.φ)
    (t : 𝓞 E → R) (t' : 𝓞 E → R') (ht : ∀ a, ψ (t' a) = t (g.s a)) :
    (∀ a, (u ≫ Y.m.φ) ≫ (Y.t.act.act a).left = spMap (epsMul (t a)) ≫ u ≫ Y.m.φ) ↔
      ∀ a, (u₃ ≫ Y'.m.φ) ≫ (Y'.t.act.act a).left = spMap (epsMul (t' a)) ≫ u₃ ≫ Y'.m.φ := by
  have hm : ∀ b, ((u ≫ Y.m.φ) ≫ (Y.t.act.act b).left = spMap (epsMul (t b)) ≫ u ≫ Y.m.φ) ↔
      (u ≫ Y.m0.toSABMap.φ) ≫ (Xo.univ.t.act.act b).left = spMap (epsMul (t b)) ≫ u ≫ Y.m0.toSABMap.φ := fun b =>
    (cart_eig Y.m.cart.1 (Y.oF.t.act.act b) _ (Y.m.act b) u _ (eps_base u _ x₀ hu _)).symm.trans
      (cart_eig Y.m0.toSABMap.cart.1 (Y.oF.t.act.act b) _ (Y.m0.toSABMap.act b) u _ (eps_base u _ x₀ hu _))
  have hm' : ∀ a d, ((u₃ ≫ Y'.m.φ) ≫ (Y'.t.act.act a).left = spMap (epsMul d) ≫ u₃ ≫ Y'.m.φ) ↔
      (u₃ ≫ Y'.m0.toSABMap.φ) ≫ (Xo.univ.t.act.act a).left = spMap (epsMul d) ≫ u₃ ≫ Y'.m0.toSABMap.φ := fun a d =>
    (cart_eig Y'.m.cart.1 (Y'.oF.t.act.act a) _ (Y'.m.act a) u₃ _ (eps_base u₃ _ x₀' hu₃ _)).symm.trans
      (cart_eig Y'.m0.toSABMap.cart.1 (Y'.oF.t.act.act a) _ (Y'.m0.toSABMap.act a) u₃ _ (eps_base u₃ _ x₀' hu₃ _))
  have hb : (u ≫ Y.m0.toSABMap.φ) ≫ Xo.univ.t.G.hom =
      spMap (algebraMap R (DualNumber R)) ≫ x₀ ≫ pullback.fst _ _ := by
    rw [Category.assoc, Y.m0.toSABMap.cart.1.w, ← Category.assoc, hu, Category.assoc]
  have hn : ∀ a d, ((u ≫ Y.m0.toSABMap.φ) ≫ (Xo.univ.t.act.act (g.s a)).left =
        spMap (epsMul d) ≫ u ≫ Y.m0.toSABMap.φ) ↔
      ((u ≫ Y.m0.toSABMap.φ) ≫ n.φ) ≫ (Xo.univ.t.act.act a).left =
        spMap (epsMul d) ≫ (u ≫ Y.m0.toSABMap.φ) ≫ n.φ := fun a d =>
    cart_eig (G₁ := Xo.univ.t.G) (G₂ := Xo.univ.t.G) n.cart.1 (Xo.univ.t.act.act (g.s a)) _ (n.act a) _ _
      (eps_base _ _ _ hb _)
  have hk : ∀ a d, (((u ≫ Y.m0.toSABMap.φ) ≫ n.φ) ≫ (Xo.univ.t.act.act a).left =
        spMap (epsMul (ψ d)) ≫ (u ≫ Y.m0.toSABMap.φ) ≫ n.φ) ↔
      (u₃ ≫ Y'.m0.toSABMap.φ) ≫ (Xo.univ.t.act.act a).left = spMap (epsMul d) ≫ u₃ ≫ Y'.m0.toSABMap.φ := by
    intro a d
    have e0 : (u ≫ Y.m0.toSABMap.φ) ≫ n.φ = spMap (dualMap ψ.toRingHom) ≫ u₃ ≫ Y'.m0.toSABMap.φ := by
      rw [hc]
      exact Category.assoc _ _ _
    have e1 : spMap (epsMul (ψ d)) ≫ spMap (dualMap ψ.toRingHom) ≫ u₃ ≫ Y'.m0.toSABMap.φ =
        spMap (dualMap ψ.toRingHom) ≫ spMap (epsMul d) ≫ u₃ ≫ Y'.m0.toSABMap.φ := by
      have e2 : spMap (epsMul (ψ d)) ≫ spMap (dualMap ψ.toRingHom) =
          spMap (dualMap ψ.toRingHom) ≫ spMap (epsMul d) := sp_eps_dual ψ.toRingHom d
      rw [← Category.assoc, e2, Category.assoc]
    rw [e0, e1, Category.assoc (spMap (dualMap ψ.toRingHom))]
    constructor
    · intro h
      exact sp_dual_cancel ψ.symm.toRingHom ψ.toRingHom (fun a => by simp) h
    · intro h
      rw [h]
  constructor
  · intro h a
    have h1 := (hm (g.s a)).1 (h (g.s a))
    rw [← ht a] at h1
    exact (hm' a _).2 ((hk a _).1 ((hn a _).1 h1))
  · intro h b
    obtain ⟨a, rfl⟩ := g.s.surjective b
    refine (hm _).2 ?_
    rw [← ht a]
    exact (hn a _).2 ((hk a _).2 ((hm' a _).1 (h a)))
end GlobalTheory.CompanionTheory.Ar.LieTw
