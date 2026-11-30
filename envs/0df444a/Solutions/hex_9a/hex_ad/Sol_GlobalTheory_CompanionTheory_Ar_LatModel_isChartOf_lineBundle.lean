-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatModel.isChartOf_lineBundle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:55:26.747268+00:00
-- url     : https://prove2.me/submissions/279a37ac-293b-4676-bfd2-476393375b2b

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {K : Type} [Fintype K] {ι : K → Type}
namespace GlobalTheory.CompanionTheory.Ar.LatModel
theorem _root_.solution {o : Type} [CommRing o] [Algebra o Ω] {y : (Σ k, ι k) → Ω}
    (hT : CoordTie o ξ (seg y)) (d : ℕ) {L : Lat ξ Ω} (hL : L.IsDegOn Set.univ y (fun _ => d) 1) :
    L.IsChartOf (seg y) (ReciprocityTheory.ChartRestriction.G.Geo.lineBundle o (seg y) d).lat := by
  intro c hc e
  have key : ∀ p : Cpt ξ, InChart ξ (seg y) c p → (e ∈ L p ↔ e / seg y c ^ d ∈ regAt ξ p) := by
    intro p hp
    rw [hL.2 p trivial c hp, Submodule.mem_span_singleton]
    have : (∏ k, y ⟨k, c k⟩ ^ (d : ℤ)) • (1 : Ω) = seg y c ^ d := by
      simp [seg, Finset.prod_pow]
    rw [this]
    constructor
    · rintro ⟨s, rfl⟩
      show (s : Ω) * _ / _ ∈ _
      rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hc)]; exact s.2
    · intro h
      exact ⟨⟨_, h⟩, div_mul_cancel₀ _ (pow_ne_zero _ hc)⟩
  show e ∈ ReciprocityTheory.ChartRestriction.G.Geo.lineLat o (seg y) d c ↔ _
  rw [ReciprocityTheory.ChartRestriction.G.Geo.mem_lineLat]
  constructor
  · rintro ⟨s, hs, rfl⟩ p hp
    rw [key p hp, mul_div_cancel_right₀ _ (pow_ne_zero _ hc)]
    exact (hT.ring c hc s).1 hs p hp
  · intro h
    exact ⟨_, (hT.ring c hc _).2 fun p hp => (key p hp).1 (h p hp), div_mul_cancel₀ _ (pow_ne_zero _ hc)⟩
end GlobalTheory.CompanionTheory.Ar.LatModel
