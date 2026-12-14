-- Prove2me | solution 1 for ManyBodyChirality.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:51:49.941407+00:00
-- url     : https://prove2.me/submissions/b70c3cdb-45c2-426e-a45d-f557d4712e4f

import Mathlib
import Definitions.hex_aa.hex_d3.Def_ManyBodyChirality_AnyonTheory

open Matrix

open ManyBodyChirality

namespace P2M_b60d3c92

lemma omega_zpow_eq_iff (d : ℕ) (hd : 0 < d) (m n : ℤ) :
    omega d ^ m = omega d ^ n ↔ (m : ZMod d) = (n : ZMod d) := by
  have hprim : IsPrimitiveRoot (omega d) d := by
    unfold omega
    exact Complex.isPrimitiveRoot_exp d hd.ne'
  have hne : omega d ≠ 0 := hprim.ne_zero hd.ne'
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← hprim.zpow_eq_one_iff_dvd,
    zpow_sub₀ hne, div_eq_one_iff_eq (zpow_ne_zero _ hne)]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma key_dvd (d : ℕ) (hd : 0 < d) (k m : ℤ) :
    (d : ℤ) ∣ k * m ↔ ((d / Nat.gcd d k.natAbs : ℕ) : ℤ) ∣ m := by
  have hgdef : Nat.gcd d k.natAbs = Int.gcd (d : ℤ) k := rfl
  rw [hgdef]
  set g := Int.gcd (d : ℤ) k with hg
  have hgpos : 0 < g := Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast hd.ne')
  have hcop : Int.gcd ((d : ℤ) / g) (k / g) = 1 := Int.gcd_div_gcd_div_gcd hgpos
  have hD : ((d / g : ℕ) : ℤ) = (d : ℤ) / g := by push_cast; rfl
  rw [hD]
  have h1 : (d : ℤ) = g * ((d : ℤ) / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
  have h2 : k = g * (k / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm
  have hcop' : IsCoprime ((d : ℤ) / g) (k / g) := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
  constructor
  · intro h
    rw [h1, h2, mul_assoc] at h
    have h' := (mul_dvd_mul_iff_left hg0).mp h
    exact hcop'.dvd_of_dvd_mul_left h'
  · intro h
    rw [h1, h2, mul_assoc]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right h _)

end P2M_b60d3c92

open P2M_b60d3c92 in
theorem solution (d : ℕ) (hd : 0 < d) (k : ℤ) :
    (Zkd d k).Iso (Zkd d (-k)) ↔ ∃ x : ZMod (d / Nat.gcd d k.natAbs), x ^ 2 = -1 := by
  have : NeZero d := ⟨hd.ne'⟩
  have hd'dvd : d / Nat.gcd d k.natAbs ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d k.natAbs)
  have hd'pos : 0 < d / Nat.gcd d k.natAbs :=
    Nat.div_pos (Nat.gcd_le_left _ hd) (Nat.gcd_pos_of_pos_left _ hd)
  have : NeZero (d / Nat.gcd d k.natAbs) := ⟨hd'pos.ne'⟩
  -- reformulate the spin condition
  have hcond : ∀ a b : ZMod d,
      (Zkd d (-k)).θ b = (Zkd d k).θ a ↔ (k : ZMod d) * (b ^ 2 + a ^ 2) = 0 := by
    intro a b
    show omega d ^ ((-k) * ((b.val : ℤ) ^ 2)) = omega d ^ (k * ((a.val : ℤ) ^ 2)) ↔ _
    rw [omega_zpow_eq_iff d hd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    constructor
    · intro h; linear_combination -h
    · intro h; linear_combination -h
  have hkey : ∀ n : ℕ, (k : ZMod d) * ((n : ZMod d) ^ 2 + 1) = 0 ↔
      ((n : ZMod (d / Nat.gcd d k.natAbs))) ^ 2 + 1 = 0 := by
    intro n
    have e1 : (k : ZMod d) * ((n : ZMod d) ^ 2 + 1) = ((k * ((n : ℤ) ^ 2 + 1) : ℤ) : ZMod d) := by
      push_cast; ring
    have e2 : ((n : ZMod (d / Nat.gcd d k.natAbs))) ^ 2 + 1 =
        ((((n : ℤ) ^ 2 + 1) : ℤ) : ZMod (d / Nat.gcd d k.natAbs)) := by
      push_cast; ring
    rw [e1, e2, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact key_dvd d hd k _
  constructor
  · rintro ⟨e, he⟩
    set l : ZMod d := e (1 : ZMod d) with hl
    have h1 : (k : ZMod d) * (l ^ 2 + 1 ^ 2) = 0 := (hcond 1 l).mp (he (1 : ZMod d))
    refine ⟨((l.val : ℕ) : ZMod (d / Nat.gcd d k.natAbs)), ?_⟩
    have h2 : (k : ZMod d) * (((l.val : ℕ) : ZMod d) ^ 2 + 1) = 0 := by
      rw [ZMod.natCast_zmod_val]; simpa using h1
    have := (hkey _).mp h2
    linear_combination this
  · rintro ⟨x, hx⟩
    have hxu : IsUnit x := IsUnit.of_mul_eq_one (-x) (by linear_combination -hx)
    obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hd'dvd hxu.unit
    have hv' : ((((v : ZMod d)).val : ℕ) : ZMod (d / Nat.gcd d k.natAbs)) = x := by
      have := congrArg Units.val hv
      rw [ZMod.unitsMap_val, IsUnit.unit_spec] at this
      rw [← this, ZMod.cast_eq_val]
    have h2 : (k : ZMod d) * ((((v : ZMod d)).val : ZMod d) ^ 2 + 1) = 0 := by
      rw [hkey, hv']; linear_combination hx
    rw [ZMod.natCast_zmod_val] at h2
    refine ⟨DistribMulAction.toAddEquiv (ZMod d) v, fun (a : ZMod d) => ?_⟩
    exact (hcond a ((v : ZMod d) * a)).mpr (by linear_combination a ^ 2 * h2)
