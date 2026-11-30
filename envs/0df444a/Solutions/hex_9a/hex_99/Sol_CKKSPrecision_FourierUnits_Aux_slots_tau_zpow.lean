-- Prove2me | solution 1 for CKKSPrecision.FourierUnits.Aux.slots_tau_zpow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:03:49.557848+00:00
-- url     : https://prove2.me/submissions/85db5499-8782-4c11-adc8-71457adbc008

import Definitions.hex_45.hex_3d.Def_CKKSPrecision_FourierUnits_fourier_construction

set_option autoImplicit false

namespace CKKSAux_fld

open CKKSPrecision.FourierUnits

theorem five_pow_two_pow_dvd (q : ℕ) : (2 : ℤ) ^ (q + 2) ∣ 5 ^ (2 ^ q) - 1 := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    have h2 : (2 : ℤ) ∣ 5 ^ (2 ^ q) + 1 := by
      have : Odd ((5 : ℤ) ^ (2 ^ q)) := Odd.pow (by decide)
      obtain ⟨c, hc⟩ := this
      exact ⟨c + 1, by rw [hc]; ring⟩
    have e : (5 : ℤ) ^ (2 ^ (q + 1)) - 1 = (5 ^ (2 ^ q) - 1) * (5 ^ (2 ^ q) + 1) := by
      rw [pow_succ, pow_mul]; ring
    rw [e, pow_succ]
    exact mul_dvd_mul ih h2

theorem coprime_five (r : ℕ+) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) (j : ℕ) :
    Nat.Coprime (5 ^ j) ((conductor r : ℕ+) : ℕ) := by
  obtain ⟨q, hq⟩ := hp
  have : ((conductor r : ℕ+) : ℕ) = 2 ^ (q + 2) := by
    show 4 * (r : ℕ) = _
    rw [hq, pow_add]; ring
  rw [this]
  exact Nat.Coprime.pow _ _ (by decide)

/-- the unit `5` of `ZMod (4r)` -/
noncomputable def u5 (r : ℕ+) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) :
    (ZMod ((conductor r : ℕ+) : ℕ))ˣ :=
  ZMod.unitOfCoprime 5 (by simpa using coprime_five r hp 1)

theorem u5_pow_r (r : ℕ+) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) : u5 r hp ^ (r : ℕ) = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, u5, ZMod.coe_unitOfCoprime, Units.val_one]
  obtain ⟨q, hq⟩ := hp
  have hd := five_pow_two_pow_dvd q
  have hc : ((conductor r : ℕ+) : ℕ) = 2 ^ (q + 2) := by
    show 4 * (r : ℕ) = _
    rw [hq, pow_add]; ring
  have : (((5 : ℤ) ^ (2 ^ q) - 1 : ℤ) : ZMod ((conductor r : ℕ+) : ℕ)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hc]
    exact_mod_cast hd
  push_cast at this
  rw [hq]
  exact_mod_cast sub_eq_zero.mp this

theorem E_powerAut (m : ℕ+) (a : ℕ) (h : Nat.Coprime a (m : ℕ)) :
    IsCyclotomicExtension.autEquivPow (K m) (Polynomial.cyclotomic.irreducible_rat m.pos)
      (powerAut m a) = ZMod.unitOfCoprime a h := by
  unfold powerAut
  rw [dif_pos h, MulEquiv.apply_symm_apply]

theorem unitOfCoprime_five_pow (r : ℕ+) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) (j : ℕ) :
    ZMod.unitOfCoprime (5 ^ j) (coprime_five r hp j) = u5 r hp ^ j := by
  apply Units.ext
  rw [ZMod.coe_unitOfCoprime, Units.val_pow_eq_pow_val, u5, ZMod.coe_unitOfCoprime]
  push_cast; rfl

end CKKSAux_fld

open CKKSPrecision.FourierUnits CKKSAux_fld in
theorem solution (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q)
    (k : ℤ) (j j' : Fin (r : ℕ)) (hj : (j'.val : ℤ) ≡ (j.val : ℤ) + k [ZMOD ((r : ℕ) : ℤ)])
    (z : K (conductor r)) :
    slots r j (((tau r) ^ k) z) = slots r j' z := by
  set E := IsCyclotomicExtension.autEquivPow (K (conductor r))
    (Polynomial.cyclotomic.irreducible_rat (conductor r).pos) with hE
  have key : powerAut (conductor r) (5 ^ j.val) * (tau r) ^ k =
      powerAut (conductor r) (5 ^ j'.val) := by
    apply E.injective
    rw [map_mul, map_zpow, E_powerAut _ _ (coprime_five r hp _),
      E_powerAut _ _ (coprime_five r hp _)]
    have ht : E (tau r) = u5 r hp := by
      unfold tau
      rw [E_powerAut _ _ (by simpa using coprime_five r hp 1)]
      rfl
    rw [ht, unitOfCoprime_five_pow r hp, unitOfCoprime_five_pow r hp]
    obtain ⟨c, hc⟩ := (Int.modEq_iff_dvd.mp hj.symm)
    have hj' : (j'.val : ℤ) = (j.val : ℤ) + k + (r : ℕ) * c := by linarith
    have h1 : u5 r hp ^ j'.val = u5 r hp ^ ((j'.val : ℕ) : ℤ) := (zpow_natCast _ _).symm
    have h2 : u5 r hp ^ (((r : ℕ)) : ℤ) = 1 := by rw [zpow_natCast, u5_pow_r]
    rw [h1, hj', zpow_add, zpow_add, zpow_mul, h2, one_zpow, mul_one, zpow_natCast]
  unfold slots embedding
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [← key]
  rfl
