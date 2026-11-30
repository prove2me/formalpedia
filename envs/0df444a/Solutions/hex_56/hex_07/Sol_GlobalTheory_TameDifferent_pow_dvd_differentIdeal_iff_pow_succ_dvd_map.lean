-- Prove2me | solution 1 for GlobalTheory.TameDifferent.pow_dvd_differentIdeal_iff_pow_succ_dvd_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:05:13.494998+00:00
-- url     : https://prove2.me/submissions/06e98285-27ca-48ae-a788-299ff43e1a99

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
import Theorems.hex_20.hex_81.Thm_GlobalTheory_TameDifferent_not_pow_dvd_differentIdeal
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm



set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.TameDifferent
open nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
namespace GlobalTheory.TameDifferent
theorem _root_.solution : ∀ (A B : Type) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
    [Module.IsTorsionFree A B] [CharZero (IsLocalRing.ResidueField A)] (Q : Ideal B) [Q.IsMaximal]
    [Q.LiesOver (IsLocalRing.maximalIdeal A)] (n : ℕ),
    Q ^ n ∣ differentIdeal A B ↔ Q ^ (n + 1) ∣ (IsLocalRing.maximalIdeal A).map (algebraMap A B) := by
  intro A B _ _ _ _ _ _ _ _ _ Q _ _ n
  have hm : IsLocalRing.maximalIdeal A ≠ ⊥ := IsDiscreteValuationRing.not_a_field A
  have hm' : (IsLocalRing.maximalIdeal A).map (algebraMap A B) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)).not.mpr hm
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hm Q
  obtain ⟨R, h₁, h₂⟩ := Ideal.eq_prime_pow_mul_coprime hm' Q
  set e := Multiset.count Q
    (UniqueFactorizationMonoid.normalizedFactors ((IsLocalRing.maximalIdeal A).map (algebraMap A B)))
  have hQm : Q ∣ (IsLocalRing.maximalIdeal A).map (algebraMap A B) :=
    Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr Ideal.LiesOver.over.le)
  have hk : ∀ k, Q ^ k ∣ (IsLocalRing.maximalIdeal A).map (algebraMap A B) ↔ k ≤ e := by
    intro k
    constructor
    · intro h
      by_contra hlt
      push_neg at hlt
      have h3 : Q ^ e * Q ∣ Q ^ e * R := by
        rw [← pow_succ, ← h₂]
        exact (pow_dvd_pow Q hlt).trans h
      have h4 : Q ∣ R := (mul_dvd_mul_iff_left (pow_ne_zero _ hQ0)).mp h3
      have h5 : R ≤ Q := Ideal.dvd_iff_le.mp h4
      apply (Ideal.IsMaximal.ne_top ‹Q.IsMaximal›)
      rw [← h₁]
      exact le_antisymm le_sup_left (sup_le le_rfl h5)
    · intro h
      rw [h₂]
      exact (pow_dvd_pow Q h).trans (dvd_mul_right _ _)
  have he : e ≠ 0 := by
    have := (hk 1).mp (by simpa using hQm)
    omega
  obtain ⟨k, hke⟩ := Nat.exists_eq_succ_of_ne_zero he
  have : CharZero A := RingHom.charZero (IsLocalRing.residue A)
  have : CharZero (FractionRing A) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
  have : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) (FractionRing B) :=
    IsIntegralClosure.isLocalization _ (FractionRing A) _ _
  have : FiniteDimensional (FractionRing A) (FractionRing B) := .of_isLocalization A B A⁰
  have : Algebra.IsSeparable (FractionRing A) (FractionRing B) := inferInstance
  have hc : CharZero (A ⧸ IsLocalRing.maximalIdeal A) :=
    inferInstanceAs (CharZero (IsLocalRing.ResidueField A))
  have : Algebra.IsSeparable (A ⧸ IsLocalRing.maximalIdeal A) (B ⧸ Q) := by
    let := Ideal.Quotient.field (IsLocalRing.maximalIdeal A)
    let := Ideal.Quotient.field Q
    infer_instance
  have hD1 : Q ^ (e - 1) ∣ differentIdeal A B :=
    pow_sub_one_dvd_differentIdeal A Q e hm ((hk e).mpr le_rfl)
  have hD2 : ¬ Q ^ e ∣ differentIdeal A B := by
    rw [hke]
    refine not_pow_dvd_differentIdeal (p := IsLocalRing.maximalIdeal A) Q R hQ0 k (Ideal.isCoprime_iff_sup_eq.mpr h₁) ?_ ?_
    · rw [h₂, hke]
    · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [hk (n + 1)]
  constructor
  · intro h
    by_contra hlt
    exact hD2 ((pow_dvd_pow Q (by omega)).trans h)
  · intro h
    exact (pow_dvd_pow Q (by omega)).trans hD1
end GlobalTheory.TameDifferent
