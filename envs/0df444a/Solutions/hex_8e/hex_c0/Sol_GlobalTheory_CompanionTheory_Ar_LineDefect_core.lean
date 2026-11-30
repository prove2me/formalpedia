-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LineDefect.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:15:19.899493+00:00
-- url     : https://prove2.me/submissions/553bc493-f62a-4e46-8a20-58c67a458829

import Mathlib
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_72.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionNormIsomorphicLines
import Theorems.hex_a1.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_LineDefect_cone_of_form
import Theorems.hex_ae.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_LineDefect_coneS_eq_zero
import Theorems.hex_15.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_LineDefect_evS_coneS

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
theorem _root_.solution (hy : ∀ k, y ⟨k, c k⟩ ≠ 0) (hr : ∀ p, (r p : Ω) * y ⟨p.1, c p.1⟩ = y p)
    (hw : ∀ p, w ⟨p.1, c p.1⟩ * φ (r p) = w p) {f g u v : MRing ι} {α γ : K → ℕ} (hf : IsMultiHomog f α)
    (hg : IsMultiHomog g γ) (hG : aeval r g ≠ 0) (huv : u * f - v * g ∈ mCoordIdeal y) {s₁ s₂ : S}
    (hs : s₂ * aeval r f = s₁ * aeval r g) :
    evC w u * φ s₁ * ∏ k, w ⟨k, c k⟩ ^ α k = evC w v * φ s₂ * ∏ k, w ⟨k, c k⟩ ^ γ k := by
  have h0 := coneS_eq_zero hy hr huv
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
  have hcf : coneS S r f = (∏ k, MvPolynomial.X k ^ α k) * MvPolynomial.C (aeval r f) := cone_of_form r hf
  have hcg : coneS S r g = (∏ k, MvPolynomial.X k ^ γ k) * MvPolynomial.C (aeval r g) := cone_of_form r hg
  have hCG : (MvPolynomial.C (aeval r g) : MvPolynomial K S) ≠ 0 := by
    exact (map_ne_zero_iff (MvPolynomial.C : S →+* MvPolynomial K S) (MvPolynomial.C_injective K S)).2 hG
  have hcs : (MvPolynomial.C s₂ : MvPolynomial K S) * MvPolynomial.C (aeval r f) =
      MvPolynomial.C s₁ * MvPolynomial.C (aeval r g) := by
    rw [← map_mul, ← map_mul, hs]
  have key : coneS S r u * MvPolynomial.C s₁ * (∏ k, MvPolynomial.X k ^ α k) =
      coneS S r v * MvPolynomial.C s₂ * ∏ k, MvPolynomial.X k ^ γ k := by
    refine mul_left_cancel₀ hCG ?_
    rw [hcf, hcg] at h0
    linear_combination (MvPolynomial.C s₂) * h0 - (coneS S r u * ∏ k, MvPolynomial.X k ^ α k) * hcs
  have := congrArg (evS S φ c w) key
  rw [map_mul, map_mul, map_mul, map_mul, evS_coneS hw, evS_coneS hw] at this
  simpa [evS, map_prod] using this
end GlobalTheory.CompanionTheory.Ar.LineDefect
