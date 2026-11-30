-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.exists_units_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:17:47.085403+00:00
-- url     : https://prove2.me/submissions/d0ca7d86-efd1-4b0a-ab3d-76d8212fd92c

import Mathlib
import Definitions.hex_35.hex_0e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLimitOfApprox
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
import Theorems.hex_f2.hex_a7.Thm_GroundTheory_LocalField_FormalGroup_one_lt_card_residueField
import Theorems.hex_b0.hex_eb.Thm_GroundTheory_LocalField_FormalGroup_exists_sub_mul_eq_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open IsLocalRing
variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  [Finite (ResidueField A)] [IsAlgClosed (ResidueField B)]
  (σ : B →ₐ[A] B)
  (hσ : ∀ x : B, residue B (σ x) = residue B x ^ Nat.card (ResidueField A))
variable {π : A} (hπB : Irreducible (algebraMap A B π))
include hσ hπB
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution [IsAdicComplete (maximalIdeal B) B] (v : Bˣ) :
    ∃ η : Bˣ, σ η = v * η := by
  set q := Nat.card (ResidueField A)
  have hq : 1 < q := one_lt_card_residueField
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (residue B v) (n := q - 1) (by omega)
  have hv0 : residue B v ≠ 0 := (residue_ne_zero_iff_isUnit _).2 v.isUnit
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hz
    exact hv0 hz.symm
  obtain ⟨z', rfl⟩ := residue_surjective z
  have h₀ : σ z' - v * z' - 0 ∈ maximalIdeal B ^ 1 := by
    rw [pow_one, ← residue_eq_zero_iff, sub_zero, map_sub, map_mul, hσ]
    have e : residue B z' ^ q = residue B z' ^ (q - 1) * residue B z' := by
      rw [← pow_succ]; congr 1; omega
    rw [e, hz, sub_self]
  obtain ⟨x, hx, hxm⟩ := exists_sub_mul_eq_of_mem σ hσ hπB v 0 h₀
  have hxu : IsUnit x := by
    rw [← residue_ne_zero_iff_isUnit]
    rw [pow_one, ← residue_eq_zero_iff, map_sub, sub_eq_zero] at hxm
    rwa [hxm]
  refine ⟨hxu.unit, ?_⟩
  simpa [sub_eq_zero] using hx
end GroundTheory.LocalField.FormalGroup
