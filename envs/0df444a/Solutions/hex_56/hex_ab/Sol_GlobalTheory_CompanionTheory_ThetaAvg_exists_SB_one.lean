-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaAvg.exists_SB_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:00:11.324204+00:00
-- url     : https://prove2.me/submissions/c504ee95-1c83-4890-9ac4-5bbf66068a50

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_09.hex_79.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherExtra
import Definitions.hex_96.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RationalUnitsHaarCharacterOne
import Theorems.hex_98.hex_11.Thm_GroundTheory_LocalField_CongrData_add
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add
import Theorems.hex_df.hex_70.Thm_GroundTheory_LocalField_IsIrrCharacter_one_ne_zero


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
namespace GlobalTheory.CompanionTheory.ThetaAvg
theorem _root_.solution {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [T2Space X]
    {h : X → ℂ} (hh : h ∈ SB X) (h0 : h 0 = 1) {K : Set X} (hK : IsCompact K) : ∃ g ∈ SB X, ∀ x ∈ K, g x = 1 := by
  have hU : IsClopen (h ⁻¹' {1}) := hh.1.isClopen_fiber 1
  have hUc : IsCompact (h ⁻¹' {1}) := hh.2.isCompact.of_isClosed_subset hU.1 fun x hx =>
    subset_tsupport _ (by rw [Function.mem_support, show h x = 1 from hx]; exact one_ne_zero)
  have hc : IsCompact (K + h ⁻¹' {1}) := hK.add hUc
  have hV : IsClopen (K + h ⁻¹' {1}) := ⟨hc.isClosed, hU.2.add_left⟩
  refine ⟨(K + h ⁻¹' {1}).indicator 1, ⟨(LocallyConstant.indicator (1 : LocallyConstant X ℂ) hV).isLocallyConstant,
    HasCompactSupport.intro hc fun x hx => Set.indicator_of_notMem hx _⟩, fun x hx => ?_⟩
  exact Set.indicator_of_mem (show x ∈ K + h ⁻¹' {1} from ⟨x, hx, 0, h0, add_zero x⟩) _
end GlobalTheory.CompanionTheory.ThetaAvg
