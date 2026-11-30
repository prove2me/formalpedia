-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic.exists_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:21:55.744861+00:00
-- url     : https://prove2.me/submissions/d9fd2479-4bd9-4b93-8426-eb0d6857dd27

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Definitions.hex_76.hex_54.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IntegralClosurePlaceRingsDataStatement
import Definitions.hex_56.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormScaleConjugateInvariantStatement
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_ae.hex_93.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProdNormEmbeddingsEqAbsNorm
import Definitions.hex_fe.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BirationalLatticeHeightFormula
import Theorems.hex_9b.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OfAdelic_inChart_ne
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_73.hex_08.Thm_GlobalTheory_T_exists_pow_section_associated_global_element
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic
open UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {F : Type} [Field F] [NumberField F]
variable {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic
theorem _root_.solution {y : (Σ k, ι k) → Ω} {φ : F →+* Ω} {L : Lat ξ E} {e₀ : E} {c₀ : Ω} {a : K → ℤ}
    {r : HeightOneSpectrum (𝓞 F) →₀ ℚ}
    (hT : CoordTie ℤ ξ (fun c' : (k : K) → ι k => ∏ k, y ⟨k, c' k⟩)) (hN : NormalCpt ξ)
    (hD : L.IsDegOn Set.univ y a e₀) (hc0 : c₀ ≠ 0)
    (hloc : ∀ p : Cpt ξ, ((∀ a : F, φ a ∈ regAt ξ p) ∧ OrderAt L (c₀ • e₀) 1 1 0 p) ∨
      ∃ (v : HeightOneSpectrum (𝓞 F)) (π : F) (m : ℕ) (n : ℤ), (∀ a : F, v.valuation F a ≤ 1 → φ a ∈ regAt ξ p) ∧
        v.valuation F π = WithZero.exp (-1 : ℤ) ∧ 0 < m ∧ (n : ℚ) = m * r v ∧ OrderAt L (c₀ • e₀) (φ π) m n p) :
    ∃ (M : ℕ) (α : F), 0 < M ∧ α ≠ 0 ∧
      (∀ v : HeightOneSpectrum (𝓞 F), ∃ n : ℤ, (n : ℚ) = M * r v ∧ v.valuation F α = WithZero.exp (-n)) ∧
      ∀ (c : ∀ k, ι k) (p : Cpt ξ), InChart ξ (fun c' : (k : K) → ι k => ∏ k, y ⟨k, c' k⟩) c p →
        unitAt ξ p ((c₀ / ∏ k, y ⟨k, c k⟩ ^ a k) ^ M / φ α) := by
  classical
  have he₀ : e₀ ≠ 0 := hD.1
  have hBne : ∀ (c : ∀ k, ι k) (p : Cpt ξ), InChart ξ (fun c' : (k : K) → ι k => ∏ k, y ⟨k, c' k⟩) c p →
      (∏ k, y ⟨k, c k⟩ ^ a k) ≠ 0 := fun c p h =>
    Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (inChart_ne h k)
  choose cp hcp using hT.cover
  have hL : ∀ p, L p = Submodule.span (regAt ξ p) {(∏ k, y ⟨k, cp p k⟩ ^ a k) • e₀} := fun p =>
    hD.2 p trivial (cp p) (hcp p)
  let s : Cpt ξ → Ω := fun p => c₀ / ∏ k, y ⟨k, cp p k⟩ ^ a k
  have hs0 : ∀ p, s p ≠ 0 := fun p => div_ne_zero hc0 (hBne _ p (hcp p))
  have hσ : ∀ p, c₀ • e₀ = s p • (∏ k, y ⟨k, cp p k⟩ ^ a k) • e₀ := fun p => by
    rw [smul_smul, div_mul_cancel₀ _ (hBne _ p (hcp p))]
  have hpl : ∀ p : Cpt ξ, ∃ o : Option (HeightOneSpectrum (𝓞 F)),
      (o = none → (∀ a : F, φ a ∈ regAt ξ p) ∧ OrderAt L (c₀ • e₀) 1 1 0 p) ∧
      ∀ v, o = some v → ∃ (π : F) (m : ℕ) (n : ℤ), (∀ a : F, v.valuation F a ≤ 1 → φ a ∈ regAt ξ p) ∧
        v.valuation F π = WithZero.exp (-1 : ℤ) ∧ 0 < m ∧ (n : ℚ) = m * r v ∧
        OrderAt L (c₀ • e₀) (φ π) m n p := fun p => by
    rcases hloc p with h | ⟨v, π, m, n, h⟩
    · exact ⟨none, fun _ => h, fun v hv => by simp at hv⟩
    · refine ⟨some v, fun h' => by simp at h', fun w hw => ?_⟩
      obtain rfl : v = w := by simpa using hw
      exact ⟨π, m, n, h⟩
  choose pl hpl1 hpl2 using hpl
  obtain ⟨M, α, hM, hα, hv, hx⟩ := GlobalTheory.T.exists_pow_section_associated_global_element F Ω (Cpt ξ) φ (regAt ξ) s pl r
    (fun p z hz => hN p z hz)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := hpl1 p hp
      have hu := h2.unitAt (hL p) (hσ p)
      simp only [pow_one, zpow_zero, div_one] at hu
      exact ⟨h1, hu.2.1, hu.1, hu.2.2⟩)
    (fun p v hp => by
      obtain ⟨π, m, n, h1, h2, h3, h4, h5⟩ := hpl2 p v hp
      have hu := h5.unitAt (hL p) (hσ p)
      refine ⟨h1, m, n, π, h3, h4, h2, hs0 p, hu.2.1, ?_⟩
      have := hu.2.2
      rwa [inv_div] at this)
  refine ⟨M, α, hM, hα, hv, fun c p hc => ?_⟩
  have hφα : φ α ≠ 0 := (map_ne_zero φ).2 hα
  have hne : (∏ k, y ⟨k, c k⟩ ^ a k) • e₀ ≠ 0 := smul_ne_zero (hBne c p hc) he₀
  obtain ⟨u, hu, e⟩ := ZUnit.exists_of_span_eq hne ((hD.2 p trivial c hc).symm.trans (hL p))
  have hB : (∏ k, y ⟨k, c k⟩ ^ a k) = u * ∏ k, y ⟨k, cp p k⟩ ^ a k := by
    apply smul_left_injective Ω he₀
    simp only [mul_smul]
    exact e
  have hU : unitAt ξ p (s p ^ M / φ α) :=
    ⟨div_ne_zero (pow_ne_zero _ (hs0 p)) hφα, (hx p).1, by rw [inv_div]; exact (hx p).2⟩
  have : (c₀ / ∏ k, y ⟨k, c k⟩ ^ a k) ^ M / φ α = s p ^ M / φ α * u⁻¹ ^ M := by
    have h1 := hBne _ p (hcp p)
    have h2 := hu.1
    have h3 : c₀ / (u * ∏ k, y ⟨k, cp p k⟩ ^ a k) = s p * u⁻¹ := by
      simp only [s]
      field_simp
    rw [hB, h3, mul_pow]
    ring
  rw [this]
  exact ZUnit.mul hU (ZUnit.pow (ZUnit.inv hu) M)
end GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic
