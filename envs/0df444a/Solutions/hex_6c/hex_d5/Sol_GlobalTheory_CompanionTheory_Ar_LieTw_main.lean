-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieTw.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:45:03.385166+00:00
-- url     : https://prove2.me/submissions/c9eec313-381b-4460-924c-aeebc2ec5bce

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_0a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMap
import Definitions.hex_72.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptCompare
import Theorems.hex_c4.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_sp_dual_alg
import Theorems.hex_76.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_sp_inj
import Theorems.hex_52.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_exists_sp
import Theorems.hex_57.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_core
import Theorems.hex_95.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_eig_iff
import Theorems.hex_7a.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_cst_eq
import Theorems.hex_d9.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_flag_eig
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
namespace GlobalTheory.CompanionTheory.Ar.LieTw
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O O' : Type) [CommRing O] [CommRing O'] (β : O →+* c.F) (β' : O' →+* c.F) (Y : Model Xo c β) (Y' : Model Xo c β') (g : HostAut H) (Φ : Xo.X ≅ Xo.X) (n : SABMap (twistSAB Xo.univ.t g) Xo.univ.t Φ.hom) (S : Finset ℕ) (Ω Ω' : Type) [Field Ω] [Field Ω'] (K K' : Type) [Fintype K] [Fintype K'] (J : K → Type) (J' : K' → Type) [∀ k, Fintype (J k)] [∀ k, Fintype (J' k)] (y : (Σ k, J k) → Ω) (y' : (Σ k, J' k) → Ω') (A : HodgeCpt Y S y) (A' : HodgeCpt Y' S y') (Fl : A.Flag) (Fl' : A'.Flag) (ψ : A'.Ω₀ ≃+* A.Ω₀) (x₀ : Sp A.Ω₀ ⟶ Xo.XF c) (x₀' : Sp A'.Ω₀ ⟶ Xo.XF c), Mono (spMap β) → Mono (spMap β') → A.ξ₀ = x₀ ≫ Y.j → A'.ξ₀ = x₀' ≫ Y'.j → spMap ψ.toRingHom ≫ x₀' ≫ pullback.fst _ _ = x₀ ≫ pullback.fst _ _ ≫ Φ.hom → spMap ψ.toRingHom ≫ x₀' ≫ pullback.snd _ _ = x₀ ≫ pullback.snd _ _ → ∃ θ : Fl.Li₀ ≃+ Fl'.Li₀, (∀ (a : A'.Ω₀) e, θ (ψ a • e) = a • θ e) ∧ (∀ e, TwTan n Y Y' (Fl.M₀.pt e).left (spMap (dualMap ψ.toRingHom) ≫ (Fl'.M₀.pt (θ e)).left)) ∧ ∀ s s', labelEmb c s' = (labelEmb c s).comp g.s.toRingHom → ∀ e, e ∈ Fl.V₀ s ↔ θ e ∈ Fl'.V₀ s' := by
  intro E _ _ _ H D l Xo c O O' _ _ β β' Y Y' g Φ n S Ω Ω' _ _ K K' _ _ J J' _ _ y y' A A' Fl Fl' ψ x₀ x₀' mβ mβ' hξ hξ' h1 h2
  obtain ⟨θ, hθ, hpts⟩ := core Y Y' g Φ n ψ x₀ x₀' A.ξ₀ A'.ξ₀ hξ hξ' h1 Fl.M₀ Fl'.M₀
  obtain ⟨c₀, hc₀⟩ := exists_sp (x₀ ≫ pullback.snd _ _)
  obtain ⟨c₀', hc₀'⟩ := exists_sp (x₀' ≫ pullback.snd _ _)
  have hcst := cst_eq A mβ x₀ hξ c₀ hc₀
  have hcst' := cst_eq A' mβ' x₀' hξ' c₀' hc₀'
  have hψ : c₀ = ψ.toRingHom.comp c₀' := sp_inj (by
    rw [hc₀, ← sp_comp, hc₀', h2])
  refine ⟨θ, hθ, fun e => ?_, fun s s' hs e => ?_⟩
  · obtain ⟨u, u₃, a1, a2, a3, a4, a5⟩ := hpts e
    refine ⟨u, spMap (dualMap ψ.toRingHom) ≫ u₃, a1, by rw [Category.assoc, a2], ?_, ?_⟩
    · exact (Category.assoc _ _ _).trans a5
    · have e1 : (spMap (dualMap ψ.toRingHom) ≫ u₃) ≫ Y'.oF.t.G.hom =
          spMap (algebraMap A.Ω₀ (DualNumber A.Ω₀)) ≫ spMap ψ.toRingHom ≫ x₀' := by
        rw [Category.assoc, a4, ← Category.assoc, sp_dual_alg, Category.assoc]
      rw [← Category.assoc _ Y'.oF.t.G.hom, e1, ← Category.assoc u, a3]
      simp only [Category.assoc]
      rw [h2]
  · rw [flag_eig A Fl c₀ hcst, flag_eig A' Fl' c₀' hcst']
    obtain ⟨u, u₃, a1, a2, a3, a4, a5⟩ := hpts e
    rw [← a1, ← a2]
    refine eig_iff Y Y' g Φ n ψ x₀ x₀' u u₃ a3 a4 a5 (fun a => c₀ (labelEmb c s a)) (fun a => c₀' (labelEmb c s' a)) ?_
    intro a
    rw [hs, hψ]
    rfl
end GlobalTheory.CompanionTheory.Ar.LieTw
