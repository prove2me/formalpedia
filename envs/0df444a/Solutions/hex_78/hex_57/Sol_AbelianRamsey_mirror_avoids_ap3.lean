-- Prove2me | solution 1 for AbelianRamsey.mirror_avoids_ap3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:25:53.897981+00:00
-- url     : https://prove2.me/submissions/6850fc3e-e7d9-4fb4-a772-7972f5c48023

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E
import Theorems.hex_cf.hex_5b.Thm_AbelianRamsey_mirror_blockWt_when_not_dvd

open AbelianRamsey

theorem solution (h p n : Nat) (hh : 2 ≤ h) (hp1 : 1 ≤ p)
    (hgcd : Nat.gcd p h = 1) :
    ¬ HasAbAntiPower3 (mirrorS h p) n := by
  rintro ⟨m, i, hm, _, h12, h23, h13⟩
  by_cases hndvd : m % h ≠ 0
  · have b1 := mirror_blockWt_when_not_dvd h p i m hh hp1 hgcd hndvd
    have b2 := mirror_blockWt_when_not_dvd h p (i + m) m hh hp1 hgcd hndvd
    have b3 := mirror_blockWt_when_not_dvd h p (i + 2 * m) m hh hp1 hgcd hndvd
    omega
  · have hm0 : m % h = 0 := by omega
    have hq_m := Nat.div_add_mod m h
    have hm_eq : m = h * (m / h) := by omega
    have h2m_mod : (2 * m) % (2 * h) = 0 := by
      let qm := m / h
      have hm_q : m = h * qm := hm_eq
      have : 2 * m = (2 * h) * qm := by
        calc 2 * m = 2 * (h * qm) := congrArg (2 * ·) hm_q
          _ = (2 * h) * qm := (Nat.mul_assoc 2 h qm).symm
      rw [this, Nat.mul_mod_right]
    have hper : ∀ t, (t + 2 * m) % (2 * h) = t % (2 * h) := by
      intro t
      rw [Nat.add_mod, h2m_mod, Nat.add_zero, Nat.mod_mod]
    have hshift : ∀ t, mirrorS h p (t + 2 * m) = mirrorS h p t + 2 * (m / h) * p := by
      intro t
      unfold mirrorS
      rw [hper t]
      have htp : (t + 2 * m) * p = t * p + (2 * (m / h) * p) * h := by
        rw [Nat.add_mul]
        have h1 : 2 * m * p = (2 * (m / h) * p) * h := by
          let q := m / h
          have hm_q : m = h * q := hm_eq
          calc 2 * m * p = 2 * (h * q) * p := by rw [hm_q]
            _ = ((2 * h) * q) * p := by rw [Nat.mul_assoc 2 h q]
            _ = ((h * 2) * q) * p := by rw [Nat.mul_comm 2 h]
            _ = (h * (2 * q)) * p := by rw [Nat.mul_assoc h 2 q]
            _ = h * ((2 * q) * p) := by rw [Nat.mul_assoc h (2 * q) p]
            _ = (2 * q * p) * h := by rw [Nat.mul_comm]
        rw [h1]
      rw [htp, Nat.add_mul_div_right _ _ (by omega)]
      by_cases ht : t % (2 * h) = h
      · simp only [ht, ite_true]
        have hq2 := Nat.div_add_mod t (2 * h)
        have ht_ge : h ≤ t := by omega
        have hge1 : 1 ≤ (t * p) / h := by
          have : h * 1 ≤ t * p := Nat.mul_le_mul ht_ge hp1
          have hdiv := Nat.div_le_div_right (c := h) this
          rw [Nat.mul_div_cancel_left 1 (by omega)] at hdiv
          exact hdiv
        omega
      · simp only [ht, ite_false, Nat.sub_zero]
    have heq13 : blockWt (mirrorS h p) (i + 2 * m) m = blockWt (mirrorS h p) i m := by
      unfold blockWt
      have hrew : i + 2 * m + m = (i + m) + 2 * m := by omega
      rw [hrew, hshift (i + m), hshift i]
      omega
    exact h13 heq13.symm
