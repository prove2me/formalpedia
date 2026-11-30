-- Prove2me | solution 1 for GlobalTheory.ExpCount.eq_zero_of_modEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:10:10.813497+00:00
-- url     : https://prove2.me/submissions/b92c1660-1249-41a3-a2dc-8479a562a939

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_34.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardExponentTuplesModEqOneOfPrimeNotDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.ExpCount
namespace GlobalTheory.ExpCount
theorem _root_.solution (q l m k c : ℕ) (hq : 2 ≤ q) (hl : l.Prime) (hm : 0 < m) (hlm : ¬ l ∣ m)
    (hreg : Reg q m k) (hc : c < l * m) (hlc : l ∣ c)
    (h : k * (∑ i ∈ Finset.range l, q ^ (m * i)) * q ^ c ≡ k * ∑ i ∈ Finset.range l, q ^ (m * i)
      [MOD q ^ (l * m) - 1]) : c = 0 := by
  set S : ℕ := ∑ i ∈ Finset.range l, q ^ (m * i) with hS
  have hSpos : 0 < S := Finset.sum_pos (fun i _ => by positivity) ⟨0, Finset.mem_range.2 hl.pos⟩
  have hgeom : ((q ^ (l * m) - 1 : ℕ) : ℤ) = ((q : ℤ) ^ m - 1) * (S : ℤ) := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), hS]
    push_cast
    have e : ∑ i ∈ Finset.range l, (q : ℤ) ^ (m * i) = ∑ i ∈ Finset.range l, ((q : ℤ) ^ m) ^ i :=
      Finset.sum_congr rfl fun i _ => by rw [pow_mul]
    rw [e, mul_comm ((q : ℤ) ^ m - 1), geom_sum_mul, ← pow_mul, mul_comm m l]
  have h1 := Nat.modEq_iff_dvd.1 h
  rw [hgeom] at h1
  push_cast at h1
  have h2 : ((q : ℤ) ^ m - 1) ∣ (k : ℤ) - k * (q : ℤ) ^ c := by
    have h1' : ((q : ℤ) ^ m - 1) * S ∣ ((k : ℤ) - k * (q : ℤ) ^ c) * S := by
      convert h1 using 1; ring
    exact (mul_dvd_mul_iff_right (by exact_mod_cast hSpos.ne')).1 h1'
  have h3 : ((q : ℤ) ^ m - 1) ∣ (k : ℤ) - k * (q : ℤ) ^ (c % m) := by
    have hc' : (q : ℤ) ^ c = ((q : ℤ) ^ m) ^ (c / m) * (q : ℤ) ^ (c % m) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have e : (k : ℤ) - k * (q : ℤ) ^ (c % m) = ((k : ℤ) - k * (q : ℤ) ^ c)
        + k * (q : ℤ) ^ (c % m) * (((q : ℤ) ^ m) ^ (c / m) - 1 ^ (c / m)) := by
      rw [hc']; ring
    rw [e]
    exact dvd_add h2 (Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ _) _)
  have hmc : m ∣ c := by
    by_contra hne
    have hd : 0 < c % m := Nat.pos_of_ne_zero (fun h0 => hne (Nat.dvd_of_mod_eq_zero h0))
    apply hreg (c % m) hd (Nat.mod_lt c hm)
    apply Nat.modEq_iff_dvd.2
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
    push_cast
    exact h3
  have hcop : Nat.Coprime l m := (Nat.Prime.coprime_iff_not_dvd hl).2 hlm
  exact Nat.eq_zero_of_dvd_of_lt (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hlc hmc) hc
end GlobalTheory.ExpCount
