-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.LocModel.exists_localisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:54:34.413245+00:00
-- url     : https://prove2.me/submissions/61566cf9-5dd1-4d48-9d91-a8a4f5e3d5b1

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_f4.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTypeOverIntegersModel
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_7a.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperPullbackLineBundle
import Definitions.hex_cc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrModelOfNumberFieldPlace
import Theorems.hex_29.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocModel_isProper_of_coordTie
import Theorems.hex_fa.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocModel_exists_toSpec
import Theorems.hex_36.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocModel_exists_baseChange
import Theorems.hex_43.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocModel_isDVR_intAt
import Theorems.hex_52.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocModel_irreducible_intAt
import Theorems.hex_a4.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_ChartFType_main
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LocModel
namespace GlobalTheory.CompanionTheory.Ar.Flat.LocModel
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (κ : Type) [Finite κ] (x : κ → Ω) (F' : Type) [Field F'] [NumberField F'] (ψ : F' →+* Ω) (v : HeightOneSpectrum (𝓞 F')) (π : F'), (∀ q : X, genPt ξ ⤳ q) → CoordTie ℤ ξ x → NormalCpt ξ → v.valuation F' π = WithZero.exp (-1 : ℤ) → ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : Algebra O Ω) (X' : Scheme.{0}) (ξ' : Spec (CommRingCat.of Ω) ⟶ X') (s : X' ⟶ Spec (CommRingCat.of O)) (g : X' ⟶ X) (ϖ : O), IsProper s ∧ Irreducible ϖ ∧ Function.Injective (algebraMap O Ω) ∧ ξ' ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O Ω)) ∧ ξ' ≫ g = ξ ∧ IsCptGen ξ' ∧ (∀ q' : X', genPt ξ' ⤳ q') ∧ algebraMap O Ω ϖ = ψ π ∧ (∀ a : Ω, a ∈ (algebraMap O Ω).range ↔ ∃ b : F', v.valuation F' b ≤ 1 ∧ ψ b = a) ∧ (∀ (p' : Cpt ξ') (p : Cpt ξ), p.1 = g p'.1 → ∀ a : Ω, a ∈ regAt ξ' p' ↔ a ∈ regAt ξ p) ∧ ∀ p : Cpt ξ, (∀ a : F', v.valuation F' a ≤ 1 → ψ a ∈ regAt ξ p) → ∃ p' : Cpt ξ', g p'.1 = p.1 := by
  intro X Ω _ ξ κ _ x F' _ _ ψ v π hall hT hN hπ
  obtain ⟨s₀, hft, hqc, -⟩ := GlobalTheory.CompanionTheory.Ar.ChartFType.main X Ω ξ κ x hall hT
  have hprop : IsProper s₀ := isProper_of_coordTie hall hT s₀
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s₀
  obtain ⟨t, ht, hst⟩ := exists_toSpec hall hT.gen (ψ.comp (algebraMap (𝓞 F') F')) fun a q =>
    hN q _ ((map_isIntegral_int ψ (RingOfIntegers.isIntegral_coe a)).tower_top)
  have htp : IsProper t := by
    have e : t ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ (𝓞 F'))) = s₀ := specZIsTerminal.hom_ext _ _
    have : IsProper (t ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ (𝓞 F')))) := e ▸ hprop
    exact IsProper.of_comp t (Spec.map (CommRingCat.ofHom (algebraMap ℤ (𝓞 F'))))
  let alg : Algebra (intAt v) Ω := (ψ.comp (intAt v).subtype).toAlgebra
  have hmap : ∀ b : intAt v, algebraMap (intAt v) Ω b = ψ (b : F') := fun _ => rfl
  obtain ⟨X', ξ', s, g, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_baseChange (O := intAt v) v.asIdeal.primeCompl hall hT.gen t ht hst
  have hπ1 : v.valuation F' π ≤ 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num
  refine ⟨intAt v, inferInstance, inferInstance, isDVR_intAt v, alg, X', ξ', s, g, ⟨π, hπ1⟩, h1,
    irreducible_intAt v hπ, ?_, h2, h3, h4, h5, rfl, ?_, h6, fun p hp => h7 p fun b => hp _ b.2⟩
  · intro a b h
    exact Subtype.ext (ψ.injective h)
  · intro a
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, b.2, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
end GlobalTheory.CompanionTheory.Ar.Flat.LocModel
