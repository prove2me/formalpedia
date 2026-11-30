-- Prove2me | solution 1 for UpperTheory.exists_valuation_extension_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:37:56.284862+00:00
-- url     : https://prove2.me/submissions/7fd48663-3794-466f-ae12-3e9a074a2536

import Mathlib
import Definitions.hex_67.hex_f7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralExtensionAlgClosed
import Definitions.hex_4f.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsValuationExtensionIntegral
import Theorems.hex_73.hex_09.Thm_UpperTheory_Reformulated_B_IntegralExtensionAlgClosed_exists_ringHom_extension_of_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
private theorem UpperTheory.exists_ringHom_extension_of_integral (R S K : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [Field K] [IsAlgClosed K]
    (hinj : Function.Injective (algebraMap R S)) (b : R →+* K) :
    ∃ Φ : S →+* K, Φ.comp (algebraMap R S) = b :=
  _root_.UpperTheory.Reformulated.B.IntegralExtensionAlgClosed.exists_ringHom_extension_of_integral R S K hinj b
end

set_option autoImplicit false

namespace UpperTheory
theorem _root_.solution :
    ∀ (R S K : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] [Field K] [IsAlgClosed K] (V : ValuationSubring K), Function.Injective (algebraMap R S) → ∀ b : R →+* V, ∃ Φ : S →+* V, Φ.comp (algebraMap R S) = b := by
  intro R S K _ _ _ _ _ _ V hinj b
  obtain ⟨Φ, hΦ⟩ := UpperTheory.exists_ringHom_extension_of_integral R S K hinj ((algebraMap V K).comp b)
  have hmem : ∀ s : S, Φ s ∈ V := by
    intro s
    have hs : IsIntegral R s := Algebra.IsIntegral.isIntegral s
    have h2 : IsIntegral V (Φ s) := hs.map_of_comp_eq b Φ hΦ.symm
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := K)).1 h2
    rw [← hy]; exact y.2
  refine ⟨Φ.codRestrict V hmem, ?_⟩
  ext r
  exact RingHom.congr_fun hΦ r
end UpperTheory
