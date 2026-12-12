-- Prove2me | solution 2 for AbelianRamsey.prime_modular_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:27:28.795382+00:00
-- url     : https://prove2.me/submissions/3dca9300-4ac5-45d9-af78-db16b1f24573

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (p d' : Nat) (hp : HasModInv p)
    (hd1 : 1 ≤ d') (hdp : d' < p) :
    ¬ (∀ t, 1 ≤ t → t ≤ (p - 1) / 2 → t + 2 ≤ (t * d') % p) := by
  intro hall
  rcases hp with ⟨hp5, hp_odd, hinv⟩
  let m := (p - 1) / 2
  have hm_ge : 2 ≤ m := by omega
  have hc_step : ∀ t, 1 ≤ t → t ≤ m →
      2 ≤ ((d' - 1) * t) % p ∧ ((d' - 1) * t) % p ≤ p - 2 := by
    intro t ht1 htm
    have htd : t + 2 ≤ (t * d') % p := hall t ht1 htm
    have htd_lt : (t * d') % p < p := Nat.mod_lt _ (by omega)
    have hmod_eq : ((d' - 1) * t) % p = (t * d') % p - t := by
      have hmul : t * d' = (d' - 1) * t + t := by
        rw [Nat.mul_comm t d', Nat.sub_mul, Nat.one_mul]
        have : t ≤ d' * t := Nat.le_mul_of_pos_left t hd1
        omega
      have hq := Nat.div_add_mod (t * d') p
      have hrew : (d' - 1) * t = p * ((t * d') / p) + ((t * d') % p - t) := by omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_eq]
    omega
  have hc1 : 1 ≤ d' - 1 := by
    have h1 := (hc_step 1 (Nat.le_refl 1) (by omega)).1
    by_cases h0 : d' - 1 = 0
    · rw [h0, Nat.zero_mul, Nat.zero_mod] at h1; omega
    · omega
  have hcp : d' - 1 < p := by omega
  rcases hinv (d' - 1) hc1 hcp with ⟨u, hu1, hup, huv⟩
  by_cases hum : u ≤ m
  · have hge2 := (hc_step u hu1 hum).1
    omega
  · let s := p - u
    have hs1 : 1 ≤ s := by omega
    have hsm : s ≤ m := by omega
    have hle_p2 := (hc_step s hs1 hsm).2
    have hs_mod : ((d' - 1) * s) % p = p - 1 := by
      have hsum : (d' - 1) * s + (d' - 1) * u = (d' - 1) * p := by
        rw [← Nat.mul_add]; congr 1; omega
      have hmod0 : ((d' - 1) * s + (d' - 1) * u) % p = 0 := by
        rw [hsum, Nat.mul_mod_left]
      have h1 : (((d' - 1) * s) % p + 1) % p = 0 := by
        have ha : (((d' - 1) * s) % p + ((d' - 1) * u) % p) % p = 0 := by
          rw [← Nat.add_mod]; exact hmod0
        rw [huv] at ha
        exact ha
      have hlt : ((d' - 1) * s) % p < p := Nat.mod_lt _ (by omega)
      by_cases hne : ((d' - 1) * s) % p = p - 1
      · exact hne
      · exfalso
        have hlt2 : ((d' - 1) * s) % p + 1 < p := by omega
        rw [Nat.mod_eq_of_lt hlt2] at h1
        omega
    omega
