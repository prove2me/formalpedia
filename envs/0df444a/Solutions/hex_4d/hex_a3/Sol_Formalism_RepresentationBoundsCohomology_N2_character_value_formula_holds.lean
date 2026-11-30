-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.character_value_formula_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:03:37.248858+00:00
-- url     : https://prove2.me/submissions/f8dde5de-2c28-41c8-af18-d2a4449ab618

import Definitions.hex_a3.hex_f6.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_UnitLemmaCaseALevelZero
import Definitions.hex_da.hex_5b.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SecondDescentFreePartHolds
import Theorems.hex_60.hex_fb.Thm_Formalism_RepresentationBoundsCohomology_N2_val_zero_of_not_dvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.N2
open Polynomial
private theorem w3_lemma {ℓ : ℕ} [Fact ℓ.Prime] {z : ℤ_[ℓ]} (hz : z ≠ 0) :
    emultiplicity (ℓ : ℤ_[ℓ]) z = (z.valuation : ℕ∞) := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[ℓ]ˣ, z = (u : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ z.valuation :=
    ⟨_, PadicInt.unitCoeff_spec hz⟩
  generalize z.valuation = v at hu ⊢
  rw [emultiplicity_eq_coe]
  constructor
  · rw [hu]
    exact dvd_mul_left _ _
  · rintro ⟨c, hc⟩
    have hne : (ℓ : ℤ_[ℓ]) ^ v ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero)
    have hcu : (u : ℤ_[ℓ]) = ℓ * c := by
      have h' : (u : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ v = ((ℓ : ℤ_[ℓ]) * c) * (ℓ : ℤ_[ℓ]) ^ v := by
        rw [← hu, hc]
        ring
      exact mul_right_cancel₀ hne h'
    have hU := u.isUnit
    rw [hcu] at hU
    have h1 := PadicInt.isUnit_iff.mp (isUnit_of_mul_isUnit_left hU)
    rw [PadicInt.norm_p] at h1
    have h2 : (ℓ : ℝ) = 1 := inv_eq_one.mp h1
    exact (Fact.out : ℓ.Prime).one_lt.ne' (by exact_mod_cast h2)
end Formalism.RepresentationBoundsCohomology.N2
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatChiVal := by
  intro ℓ _ hℓ χ hχ k hk
  by_cases hdk : (ℓ - 1) ∣ k
  · rw [if_pos hdk]
    obtain ⟨t, rfl⟩ := hdk
    have ht : t ≠ 0 := by
      rintro rfl
      simp at hk
    obtain ⟨a, t', ht', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht ℓ (Fact.out : ℓ.Prime).one_lt.ne'
    have hpr : Prime (ℓ : ℤ_[ℓ]) := PadicInt.prime_p
    have hodd : Odd ℓ := (Fact.out : ℓ.Prime).odd_of_ne_two hℓ
    have hv1 := hχ.2
    have hw0 : (χ : ℤ_[ℓ]) ^ (ℓ - 1) - 1 ≠ 0 := by
      intro h0
      rw [h0, PadicInt.valuation_zero] at hv1
      exact zero_ne_one hv1
    have hem1 : emultiplicity (ℓ : ℤ_[ℓ]) ((χ : ℤ_[ℓ]) ^ (ℓ - 1) - 1) = 1 := by
      rw [w3_lemma hw0, hv1]
      rfl
    have hdiv : (ℓ : ℤ_[ℓ]) ∣ (χ : ℤ_[ℓ]) ^ (ℓ - 1) - 1 := by
      have := (emultiplicity_eq_coe.mp (by rw [hem1]; rfl : emultiplicity (ℓ : ℤ_[ℓ]) ((χ : ℤ_[ℓ]) ^ (ℓ - 1) - 1) = ((1 : ℕ) : ℕ∞))).1
      simpa using this
    have hwu : ¬ (ℓ : ℤ_[ℓ]) ∣ (χ : ℤ_[ℓ]) ^ (ℓ - 1) := fun h =>
      hpr.not_isUnit (isUnit_of_dvd_unit h ((Units.isUnit χ).pow (ℓ - 1)))
    have hxy : (ℓ : ℤ_[ℓ]) ∣ ((χ : ℤ_[ℓ]) ^ (ℓ - 1)) ^ ℓ ^ a - 1 := by
      refine hdiv.trans ?_
      simpa using sub_dvd_pow_sub_pow ((χ : ℤ_[ℓ]) ^ (ℓ - 1)) 1 (ℓ ^ a)
    have hx : ¬ (ℓ : ℤ_[ℓ]) ∣ ((χ : ℤ_[ℓ]) ^ (ℓ - 1)) ^ ℓ ^ a := fun h => hwu (hpr.dvd_of_dvd_pow h)
    have hn : ¬ (ℓ : ℤ_[ℓ]) ∣ ((t' : ℕ) : ℤ_[ℓ]) := by
      rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_natCast_lt_one_iff]
      exact ht'
    have e1 := emultiplicity_pow_sub_pow_of_prime hpr hxy hx hn
    have e2 := emultiplicity_pow_prime_pow_sub_pow_prime_pow hpr hodd (y := 1) (by simpa using hdiv)
      (by simpa using hwu) a
    rw [one_pow] at e1 e2
    have key : emultiplicity (ℓ : ℤ_[ℓ]) ((χ : ℤ_[ℓ]) ^ ((ℓ - 1) * (ℓ ^ a * t')) - 1) = ((1 + a : ℕ) : ℕ∞) := by
      rw [pow_mul, pow_mul, e1, e2, hem1]
      push_cast
      ring
    have hne : (χ : ℤ_[ℓ]) ^ ((ℓ - 1) * (ℓ ^ a * t')) - 1 ≠ 0 := by
      intro h0
      rw [h0, emultiplicity_zero] at key
      exact ENat.top_ne_natCast _ key
    refine ⟨hne, ?_⟩
    have hv := w3_lemma hne
    rw [key] at hv
    have hv' : PadicInt.valuation ((χ : ℤ_[ℓ]) ^ ((ℓ - 1) * (ℓ ^ a * t')) - 1) = 1 + a := by
      exact_mod_cast hv.symm
    rw [hv']
    have hl1 : ℓ - 1 ≠ 0 := by have := (Fact.out : ℓ.Prime).two_le; omega
    have ht0 : t' ≠ 0 := by
      rintro rfl
      exact ht' (dvd_zero _)
    rw [padicValNat.mul hl1 (mul_ne_zero (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero) ht0),
      padicValNat.mul (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero) ht0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd ht',
      padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
    ring
  · rw [if_neg hdk]
    exact val_zero_of_not_dvd (fun h => hdk (hχ.1 k h))
end Formalism.RepresentationBoundsCohomology.N2
