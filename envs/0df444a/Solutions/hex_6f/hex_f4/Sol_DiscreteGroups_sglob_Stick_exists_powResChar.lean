-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.exists_powResChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:35.782893+00:00
-- url     : https://prove2.me/submissions/1ca38783-f821-484d-b253-77c704388eb0

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_ac.hex_2c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickTeich
import Theorems.hex_15.hex_75.Thm_DiscreteGroups_sglob_Stick_eq_of_pow_eq_one_of_mk_eq
import Theorems.hex_1a.hex_bd.Thm_DiscreteGroups_sglob_Stick_natCast_not_mem_of_dvd
import Theorems.hex_16.hex_e2.Thm_DiscreteGroups_sglob_Stick_isPrimitiveRoot_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open NumberField IsDedekindDomain nonZeroDivisors
universe u
namespace DiscreteGroups.sglob.Stick
theorem _root_.solution {A : Type*} [CommRing A] [IsDomain A] (P : Ideal A) [P.IsPrime]
    {k : Type*} [Field k] [Fintype k] (ι : k →+* A ⧸ P) {n : ℕ} (hn : n ∣ Fintype.card k - 1)
    {μ : A} (hμ : IsPrimitiveRoot μ n) :
    ∃ ρ : MulChar k A,
      (∀ x, Ideal.Quotient.mk P (ρ x) = ι x ^ ((Fintype.card k - 1) / n)) ∧ ρ ^ n = 1 := by
  classical
  have hnP : (n : A) ∉ P := natCast_not_mem_of_dvd P ι hn
  have hq1 : 0 < Fintype.card k - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hn
    omega
  have : NeZero n := ⟨hn0⟩
  set m := (Fintype.card k - 1) / n with hm
  have hmn : m * n = Fintype.card k - 1 := Nat.div_mul_cancel hn
  have hm0 : m ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hmn
    omega
  have hprim := isPrimitiveRoot_mk P hnP hμ
  have hex : ∀ x : kˣ, ∃ y : A, y ^ n = 1 ∧ Ideal.Quotient.mk P y = ι (x : k) ^ m := by
    intro x
    have hx : (ι (x : k) ^ m) ^ n = 1 := by
      rw [← pow_mul, hmn, ← map_pow, FiniteField.pow_card_sub_one_eq_one _ x.ne_zero, map_one]
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hx
    refine ⟨μ ^ i, ?_, by rw [map_pow, hi]⟩
    rw [← pow_mul, mul_comm, pow_mul, hμ.pow_eq_one, one_pow]
  choose φ hφ1 hφ2 using hex
  let Φ : kˣ →* A :=
    { toFun := φ
      map_one' := by
        refine eq_of_pow_eq_one_of_mk_eq P hnP (hφ1 1) (one_pow n) ?_
        rw [hφ2, Units.val_one, map_one, one_pow, map_one]
      map_mul' := by
        intro x y
        refine eq_of_pow_eq_one_of_mk_eq P hnP (hφ1 _) ?_ ?_
        · rw [mul_pow, hφ1, hφ1, one_mul]
        · rw [hφ2, map_mul, hφ2, hφ2, Units.val_mul, map_mul, mul_pow] }
  refine ⟨MulChar.ofUnitHom Φ.toHomUnits, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · subst hx
      rw [MulChar.map_zero, map_zero, map_zero, zero_pow hm0]
    · obtain ⟨u, rfl⟩ := (isUnit_iff_ne_zero.mpr hx)
      rw [MulChar.ofUnitHom_coe, MonoidHom.coe_toHomUnits]
      exact hφ2 u
  · ext u
    rw [MulChar.pow_apply_coe, MulChar.ofUnitHom_coe, MonoidHom.coe_toHomUnits,
      MulChar.one_apply_coe]
    exact hφ1 u
end DiscreteGroups.sglob.Stick
