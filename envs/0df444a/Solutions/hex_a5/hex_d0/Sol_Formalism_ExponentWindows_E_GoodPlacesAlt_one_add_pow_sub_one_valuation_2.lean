-- Prove2me | solution 2 for Formalism.ExponentWindows.E.GoodPlacesAlt.one_add_pow_sub_one_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:59:09.880076+00:00
-- url     : https://prove2.me/submissions/c98a62bd-226c-432f-a91a-820e9243e69d

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_21.hex_af.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_one_add_pow_coprime_unit
import Theorems.hex_d8.hex_c1.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_one_add_pow_prime_power_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {R : Type} [CommRing R]
variable [IsLocalRing R]
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution {ℓ : ℕ} (hp : ℓ.Prime) (h3 : 3 ≤ ℓ) (hl : ¬IsUnit (ℓ : R)) {x : R}
    (hx : IsUnit x) (r : ℕ) (hr : 1 ≤ r) :
    ∃ ε : Rˣ, (1 + (ℓ : R) * x) ^ r - 1 = (ε : R) * (ℓ : R) ^ (1 + padicValNat ℓ r) := by
  have : Fact ℓ.Prime := ⟨hp⟩
  have hodd : Odd ℓ := hp.odd_of_ne_two (by omega)
  obtain ⟨a, r', hr', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : r ≠ 0) ℓ hp.ne_one
  have hr0 : r' ≠ 0 := by
    rintro rfl
    exact hr' (dvd_zero _)
  have hv : padicValNat ℓ (ℓ ^ a * r') = a := by
    rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) hr0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hr', add_zero]
  have hco : Nat.Coprime r' ℓ := ((Nat.Prime.coprime_iff_not_dvd hp).2 hr').symm
  obtain ⟨y, hy, hya⟩ := one_add_pow_prime_power_unit hl hodd hx a
  obtain ⟨z, hz, hza⟩ := one_add_pow_coprime_unit hl hco a hy
  refine ⟨hz.unit, ?_⟩
  rw [hv, pow_mul, hya, hza, IsUnit.unit_spec, add_comm 1 a]
  ring
end Formalism.ExponentWindows.E.GoodPlacesAlt
