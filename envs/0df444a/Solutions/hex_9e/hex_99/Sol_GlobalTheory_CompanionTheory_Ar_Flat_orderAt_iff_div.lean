-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.orderAt_iff_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T17:31:47.782439+00:00
-- url     : https://prove2.me/submissions/36a78784-ff83-4529-9999-4e2b9af9a281

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Theorems.hex_cf.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_Flat_orderAt_iff_of_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
variable {L : Lat ξ E} {σ : E} {ϖ : Ω} {M M' : ℕ} {a a' : ℤ} {p : Cpt ξ}
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution {Λ : Lat ξ Ω} {s e : Ω} (he : e ≠ 0) (hΛ : Λ p = Submodule.span (regAt ξ p) {e}) :
    OrderAt Λ s ϖ M a p ↔ unitAt ξ p ((s / e) ^ M / ϖ ^ a) :=
  orderAt_iff_of_gen he hΛ (by rw [smul_eq_mul, div_mul_cancel₀ _ he])
end GlobalTheory.CompanionTheory.Ar.Flat
