-- Prove2me | solution 1 for GlobalTheory.Member.isDedFrac_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:13.761946+00:00
-- url     : https://prove2.me/submissions/eb55a1de-6735-424b-8324-643eac57efbd

import Mathlib
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_cb.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDedFracLocalizationAway
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Models
open GlobalTheory GlobalTheory.Member
namespace GlobalTheory.Member
theorem _root_.solution : ∀ (O F : Type) [CommRing O] [Field F] (β : O →+* F) (x : O), β x ≠ 0 → IsDedFrac β →
    ∀ (ω : Localization.Away x →+* F), ω.comp (algebraMap O (Localization.Away x)) = β → IsDedFrac ω := by
  intro O F _ _ β x hx hβ ω hω
  obtain ⟨⟨hD, hDD⟩, hc, hfr⟩ := hβ
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (map_zero β)
  have hM : Submonoid.powers x ≤ nonZeroDivisors O := powers_le_nonZeroDivisors_of_noZeroDivisors hx0
  haveI hdom : IsDomain (Localization.Away x) := IsLocalization.isDomain_localization hM
  refine ⟨⟨hdom, IsLocalization.isDedekindDomain O hM _⟩, ?_, ?_⟩
  · exact charZero_of_injective_algebraMap (IsLocalization.injective (Localization.Away x) hM)
  · letI : Algebra O F := β.toAlgebra
    letI : Algebra (Localization.Away x) F := ω.toAlgebra
    haveI : IsScalarTower O (Localization.Away x) F := IsScalarTower.of_algebraMap_eq' hω.symm
    exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers x) _ F
end GlobalTheory.Member
