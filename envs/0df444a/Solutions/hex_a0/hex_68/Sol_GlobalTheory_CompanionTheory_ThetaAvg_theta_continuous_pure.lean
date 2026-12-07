-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaAvg.theta_continuous_pure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:05.191512+00:00
-- url     : https://prove2.me/submissions/0800cef3-0e8c-402b-9687-472503123478

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_09.hex_79.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherExtra
import Definitions.hex_96.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RationalUnitsHaarCharacterOne
import Theorems.hex_78.hex_81.Thm_GlobalTheory_CompanionTheory_ThetaAvg_continuous_infPart
import Theorems.hex_02.hex_d5.Thm_GlobalTheory_CompanionTheory_ThetaAvg_continuous_finPart
import Theorems.hex_bf.hex_7d.Thm_GlobalTheory_CompanionTheory_ThetaAvg_exists_majorant
import Theorems.hex_32.hex_36.Thm_GlobalTheory_CompanionTheory_ThetaAvg_norm_schr
import Theorems.hex_02.hex_3d.Thm_GroundTheory_Automorphic_Adele2_continuous_finPart
import Theorems.hex_c6.hex_58.Thm_GroundTheory_Automorphic_Adele2_continuous_infPart
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_98.hex_11.Thm_GroundTheory_LocalField_CongrData_add
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
theorem _root_.solution [LocallyCompactSpace (AdeleRing (𝓞 F) F)] (hc : Continuous ψ) (hψ : ∀ x, ‖ψ x‖ = 1)
    {g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ} (hg : g ∈ SB (κ → FiniteAdeleRing (𝓞 F) F))
    (f : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ) :
    Continuous fun w => thetaSum F (schr ψ w (pureA F f g)) := by
  refine continuous_iff_continuousAt.mpr fun w₀ => ?_
  obtain ⟨D, hD, hw₀⟩ := exists_compact_mem_nhds w₀
  obtain ⟨s, u, hu, -, h⟩ := exists_majorant F hg (hD.image continuous_fst)
  have hp : Continuous (pureA F f g) :=
    (f.continuous.comp (continuous_infPart F)).mul (hg.1.continuous.comp (continuous_finPart F))
  refine ContinuousOn.continuousAt (continuousOn_tsum (fun ξ => Continuous.continuousOn ?_) (hu.mul_right _)
    fun ξ w hw => (norm_schr hψ _ _ _).le.trans (h f _ ⟨w, hw, rfl⟩ ξ)) hw₀
  unfold schr
  refine (hc.comp ?_).mul (hp.comp (continuous_const.add continuous_fst))
  exact (continuous_const.dotProduct continuous_snd).add (continuous_const.mul (continuous_fst.dotProduct continuous_snd))
end GlobalTheory.CompanionTheory.ThetaAvg
