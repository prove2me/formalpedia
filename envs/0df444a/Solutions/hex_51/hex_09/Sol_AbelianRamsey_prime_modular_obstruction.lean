-- Prove2me | solution 1 for AbelianRamsey.prime_modular_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:25:01.726399+00:00
-- url     : https://prove2.me/submissions/201cd953-e098-45bd-9908-fdaa3d351aa6

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (p d' : Nat) (hp : HasModInv p)
    (hd1 : 1 ≤ d') (hdp : d' < p) :
    ¬ (∀ t, 1 ≤ t → t ≤ (p - 1) / 2 → t + 2 ≤ (t * d') % p) := by
  intro h
  obtain ⟨hp5, ho, hi⟩ := hp
  obtain ⟨b, hb1, hbp, hdb⟩ := hi d' hd1 hdp
  have hbd : b * d' % p = 1 := by rw [Nat.mul_comm, hdb]
  let H := (p - 1) / 2
  have hh : p = 2 * H + 1 := by unfold H; omega
  by_cases hsmall : b ≤ H
  · have := h b hb1 hsmall
    omega
  let r := p - b
  have hr : 0 < r := by unfold r; omega
  have hrH : r ≤ H := by unfold r; omega
  have hrb : r + b = p := by unfold r; omega
  let j := H / r
  have hj : 1 ≤ j := (Nat.le_div_iff_mul_le hr).mpr (by simpa using hrH)
  have hlow : j * r ≤ H := (Nat.le_div_iff_mul_le hr).mp (Nat.le_refl j)
  have hhigh : H < (j + 1) * r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self j)
  have hsum : j + r ≤ j * r + 1 := by
    have v := Nat.mul_le_mul_right (r - 1) hj
    rw [Nat.one_mul] at v
    have w : j * (r - 1) + j = j * r := by
      rw [← Nat.mul_succ, show (r - 1).succ = r by omega]
    omega
  have hbound : (j + 1) * r + (j + 1) ≤ p + 1 := by
    rw [Nat.succ_mul]
    omega
  let t := p - (j + 1) * r
  have ht : t + (j + 1) * r = p := by unfold t; omega
  have ht1 : 1 ≤ t := by omega
  have htH : t ≤ H := by omega
  have hjp : j + 1 < p := by omega
  have heq : t + p * j = (j + 1) * b := by
    have hs : t + p * j + (j + 1) * r = (j + 1) * b + (j + 1) * r := by
      rw [Nat.add_right_comm, ht, ← Nat.mul_add, Nat.add_comm b, hrb,
        Nat.succ_mul, Nat.mul_comm j, Nat.add_comm p]
    exact Nat.add_right_cancel hs
  have hres : t * d' % p = j + 1 := by
    calc
      _ = ((t + p * j) * d') % p := by
        rw [Nat.add_mul, Nat.mul_assoc p, Nat.add_mul_mod_self_left]
      _ = j + 1 := by
        rw [heq, Nat.mul_assoc, ← Nat.mul_mod_mod, hbd, Nat.mul_one, Nat.mod_eq_of_lt hjp]
  have := h t ht1 htH
  omega
