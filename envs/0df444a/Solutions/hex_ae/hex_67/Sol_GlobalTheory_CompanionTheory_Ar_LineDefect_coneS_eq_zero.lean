-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LineDefect.coneS_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:17:50.706107+00:00
-- url     : https://prove2.me/submissions/f30b99bb-b943-4e4d-807b-0e186d158c0f

import Mathlib
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_72.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionNormIsomorphicLines

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LineDefect
open MvPolynomial AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
variable (S : Subring Ω) (φ : S →+* ℂ) (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (w : (Σ k, ι k) → ℂ)
  (r : (Σ k, ι k) → S)
variable {S φ y c w r}
namespace GlobalTheory.CompanionTheory.Ar.LineDefect
theorem _root_.solution (hy : ∀ k, y ⟨k, c k⟩ ≠ 0) (hr : ∀ p, (r p : Ω) * y ⟨p.1, c p.1⟩ = y p) {s : MRing ι}
    (hs : s ∈ mCoordIdeal y) : coneS S r s = 0 := by
  have hJ : Function.Injective (MvPolynomial.map (σ := K) S.subtype) :=
    MvPolynomial.map_injective _ Subtype.val_injective
  refine hJ ?_
  rw [map_zero]
  let Res : MvPolynomial K Ω →+* MvPolynomial K Ω :=
    eval₂Hom MvPolynomial.C fun k => MvPolynomial.C (y ⟨k, c k⟩)⁻¹ * MvPolynomial.X k
  have e : (MvPolynomial.map (σ := K) S.subtype).comp (coneS S r).toRingHom = Res.comp (mConeMap y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun n => by simp) fun p => ?_
    have h1 : ((r p : S) : Ω) = y p * (y ⟨p.1, c p.1⟩)⁻¹ := by
      rw [← hr p, mul_inv_cancel_right₀ (hy p.1)]
    simp [coneS, mConeMap, Res, h1]
    ring
  have h0 : mConeMap y s = 0 := hs
  have := RingHom.congr_fun e s
  simpa [h0] using this
end GlobalTheory.CompanionTheory.Ar.LineDefect
