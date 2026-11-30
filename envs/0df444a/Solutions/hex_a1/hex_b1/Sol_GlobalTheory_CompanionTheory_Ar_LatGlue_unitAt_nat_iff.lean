-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatGlue.unitAt_nat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:22:21.576874+00:00
-- url     : https://prove2.me/submissions/2f5166ee-bc91-4ecb-9436-5b2f1f5797ad

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_a5.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeGlueOverPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatGlue
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.LatGlue
theorem _root_.solution [CharZero Ω] (q : Cpt ξ) {n : ℕ} (hn : n ≠ 0) :
    unitAt ξ q (n : Ω) ↔ IsUnit (n : regAt ξ q) := by
  have hn' : (n : Ω) ≠ 0 := Nat.cast_ne_zero.2 hn
  constructor
  · rintro ⟨-, -, hinv⟩
    refine IsUnit.of_mul_eq_one (⟨(n : Ω)⁻¹, hinv⟩ : regAt ξ q) (Subtype.ext ?_)
    show ((n : regAt ξ q) : Ω) * (n : Ω)⁻¹ = 1
    push_cast
    exact mul_inv_cancel₀ hn'
  · rintro ⟨u, hu⟩
    refine ⟨hn', natCast_mem _ n, ?_⟩
    have h1 : (n : Ω) * (((u⁻¹ : (regAt ξ q)ˣ) : regAt ξ q) : Ω) = 1 := by
      have := congrArg (Subtype.val) (u.mul_inv)
      rw [hu] at this
      simpa using this
    rw [← eq_inv_of_mul_eq_one_right h1]
    exact Subtype.property _
end GlobalTheory.CompanionTheory.Ar.LatGlue
