-- Prove2me | solution 1 for GlobalTheory.exists_notMem_mul_eq_of_forall_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:35:51.194435+00:00
-- url     : https://prove2.me/submissions/696ca1a9-ee2e-40ad-8f13-229899811884

import Mathlib
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueExtensionOfForallNormLeOne
import Theorems.hex_14.hex_4f.Thm_GlobalTheory_exists_padic_point_one_lt_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalRing
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
  [Algebra.FiniteType ℤ A]
variable {a : A} {S : Type*} [CommRing S] [Algebra A S] [IsLocalization.Away a S]
namespace GlobalTheory
theorem _root_.solution (m : Ideal A) [m.IsMaximal] (hp : (p : A) ∈ m)
    (L : Type*) [CommRing L] [Algebra A L] [IsLocalization.AtPrime L m] [IsIntegrallyClosed L]
    (ha : a ≠ 0) {φ : S}
    (h : ∀ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
      (y : A →+* integralClosure ℤ_[p] K) (hya : y a ≠ 0),
      (maximalIdeal (integralClosure ℤ_[p] K)).comap y = m →
        ‖(IsLocalization.Away.lift a (isUnit_val_comp_of_ne_zero y hya) φ : PadicAlgCl p)‖ ≤ 1) :
    ∃ s ∉ m, ∃ b : A, algebraMap A S s * φ = algebraMap A S b := by
  by_contra hn
  push Not at hn
  obtain ⟨K, hK, H⟩ := exists_padic_point_one_lt_norm m hp L ha one_ne_zero hn
  obtain ⟨y, h1, h2, -, h3⟩ := H K le_rfl
  exact absurd (h K y h1 h2) (not_le.mpr h3)
end GlobalTheory
