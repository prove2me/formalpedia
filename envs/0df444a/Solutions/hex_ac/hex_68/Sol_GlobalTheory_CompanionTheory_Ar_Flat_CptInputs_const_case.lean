-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CptInputs.const_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:20:34.877955+00:00
-- url     : https://prove2.me/submissions/3357b678-9ee1-4e58-9c2c-04d39be54a90

import Mathlib
import Definitions.hex_9c.hex_3d.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CompactConjugacyDomainLocal
import Definitions.hex_eb.hex_40.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_DivMemLineLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CptInputs
namespace GlobalTheory.CompanionTheory.Ar.Flat.CptInputs
theorem _root_.solution (hI : CptFlatInputs) (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H)
    (l : Level H) (Xo : Moduli D l)
    (c : Coeff l) [NumberField c.F] (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (U : Set (Xo.XF c))
    (Z : CptOver Y U) (φ : FrameFn Xo c) (τ : CMType H) (t : (c.F →+* ℂ) → ℝ) (S : Finset ℕ)
    (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω)
    (𝔐 : HodgeCpt Y S y) (Fl : 𝔐.Flag) (xdeg : CMType H × Fin (D.p + D.q) → K → ℤ)
    (e : CMType H × Fin (D.p + D.q) → Ω) (hx : CMType H × Fin (D.p + D.q) → HermLine J) (A : HermLine J) (n : ℕ) :
    Z.IsGeom → FlatOnModel Z τ.1 φ → (∀ s, HasInfNorm U τ.1 φ s (t s)) →
    genPt 𝔐.ξ₀ = genPt (Z.ξ₀ ≫ Y.j) →
    (∀ x : Ω, (∃ f : Polynomial c.F, f ≠ 0 ∧ f.eval₂ 𝔐.cst x = 0) → x ∈ Set.range 𝔐.cst) →
    Birational y → IsArithVar (mCoordIdeal y) n →
    Fl.RootLines xdeg e → (∀ r, Fl.IsHodgeLine r (e r) (hx r)) →
    IsSmoothHerm A → IsConjInvariantH A → A.a = ∑ i, xdeg (τ, i) →
    (∀ (z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X) (w : (Σ k, J k) → ℂ), CoordsAt 𝔐.ξ y z w → 𝔐.Interior z →
      A.h w = ∏ i, (hx (τ, i)).h w) →
    (∀ p ∈ S, ExactModLat (𝔐.V (.inl τ)) (𝔐.V (.inr τ)) (p : Ω) (D.p + D.q)) →
    (∀ p : ℕ, p.Prime → p ∉ S →
      NumTrivMod (lineLat (𝔐.V (.inl τ)) (𝔐.V (.inr τ)) (labelRk D (.inl τ)) (labelRk D (.inr τ))
        (exteriorPower.ιMulti Ω _ (Fl.b (.inl τ))) (exteriorPower.ιMulti Ω _ (Fl.b (.inr τ)))) (p : Ω)) →
    ∃ c₀ : Ω, c₀ ≠ 0 ∧ ∀ (σ : c.F →+* ℂ) z (g h : MRing J) (dg dh : K → ℕ), PtOver y 𝔐.cst σ z → IsMultiHomog g dg →
        IsMultiHomog h dh → (∀ k, (dg k : ℤ) - dh k = A.a k) → aeval y g = c₀ * aeval y h →
          ‖evC z g‖ = Real.exp (t σ) * A.h z * ‖evC z h‖ := by
  intro hgeo hflat hnorm hgen halg hbir harith hroot hhodge hsm hconj ha hh hex hnum
  obtain ⟨c₀, r, cinf, hc₀, hcinf, -, -, -, hfin⟩ := hI E H D l Xo c Y U Z φ τ t S Ω K J y 𝔐 Fl xdeg e hx A n c.F
    (RingHom.id c.F) 𝔐.cst hgeo hflat hnorm hgen (RingHom.comp_id _) halg hbir harith hroot hhodge hsm hconj ha hh
    hex hnum
  refine ⟨c₀, hc₀, fun σ z g h dg dh hz hg hh' hd hgh => ?_⟩
  rw [hfin σ z g h dg dh hz hg hh' hd hgh, hcinf σ, RingHom.comp_id]
end GlobalTheory.CompanionTheory.Ar.Flat.CptInputs
