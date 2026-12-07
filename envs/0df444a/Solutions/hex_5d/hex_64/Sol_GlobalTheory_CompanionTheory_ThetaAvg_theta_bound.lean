-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaAvg.theta_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:01.859868+00:00
-- url     : https://prove2.me/submissions/0690720e-0575-44e8-b716-98a9c324ca39

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_09.hex_79.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherExtra
import Definitions.hex_96.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RationalUnitsHaarCharacterOne
import Theorems.hex_bf.hex_7d.Thm_GlobalTheory_CompanionTheory_ThetaAvg_exists_majorant
import Theorems.hex_32.hex_36.Thm_GlobalTheory_CompanionTheory_ThetaAvg_norm_schr
import Theorems.hex_6d.hex_78.Thm_GroundTheory_LocalField_IsUnramified_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct Pointwise Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaAvg
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {F} [Invertible (2 : AdeleRing (𝓞 F) F)] {ψ : AddChar (AdeleRing (𝓞 F) F) ℂ}
namespace GlobalTheory.CompanionTheory.ThetaAvg
theorem _root_.solution (hψ : ∀ x, ‖ψ x‖ = 1) {g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ}
    (hg : g ∈ SB (κ → FiniteAdeleRing (𝓞 F) F)) {D : Set ((κ → AdeleRing (𝓞 F) F) × (κ → AdeleRing (𝓞 F) F))}
    (hD : IsCompact D) : ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ f : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ, ∀ w ∈ D, ‖thetaSum F (schr ψ w (pureA F f g))‖ ≤
        C * (s.sup (schwartzSeminormFamily ℂ (κ → mixedEmbedding.mixedSpace F) ℂ)) f := by
  obtain ⟨s, u, hu, hu0, h⟩ := exists_majorant F hg (hD.image continuous_fst)
  refine ⟨s, ∑' ξ, u ξ, tsum_nonneg hu0, fun f w hw => ?_⟩
  refine tsum_of_norm_bounded (hu.hasSum.mul_right _) fun ξ => ?_
  rw [norm_schr hψ]
  exact h f _ ⟨w, hw, rfl⟩ ξ
end GlobalTheory.CompanionTheory.ThetaAvg
