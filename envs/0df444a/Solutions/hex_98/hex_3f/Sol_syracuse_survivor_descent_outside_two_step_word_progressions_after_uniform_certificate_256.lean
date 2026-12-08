-- Prove2me | solution 1 for syracuse_survivor_descent_outside_two_step_word_progressions_after_uniform_certificate_256
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-08T15:28:43.877948+00:00
-- url     : https://prove2.me/submissions/f6d46383-1d99-43de-9c05-32bfd2215f4a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Function.Iterate
import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate
import Theorems.hex_c1.hex_89.Thm_syracuse_survivor_descent_outside_cert512_and_finite_basin
import Theorems.hex_e0.hex_ad.Thm_syracuse_coprime_to_six_reaches_one_below_1241513984
import Theorems.hex_0c.hex_11.Thm_syracuse_survivor_descent_of_affine_certificate

open Nat
theorem solution (k q : ℕ)
    (hk : 4 ≤ k) (hq : 0 < q) (hodd : ¬2 ∣ q)
    (hsurvives : 2^k*q-1 ≤ ordCompl[2] (3^k*q-1))
    (hmiss : ¬∃ s b : ℕ, 0 < s ∧ 2^(k+s) < (3:ℕ)^k ∧
      2^(k+s+b) ≤ (3:ℕ)^(k+1) ∧ (3:ℕ)^(k+1) < 2^(k+s+b+1) ∧
      2^(s+b+1)+2^s+3 ≤ q ∧
      (3^(k+1)*q+2^s) % 2^(s+b+1) = 3 % 2^(s+b+1))
    (houtside : ¬(6 ≤ k ∧ (3^(k-1)*q) % 4^(2*k+1) = 1))
    (hnocert : ¬(∃ s d : ℕ, 0 < s ∧ 1+2^s < 3^k*q ∧
      let p := 2^(s+1)*4^d
      let u := (3^k*q-(1+2^s))/p
      (3^k*q) % p = (1+2^s) % p ∧ 2+2*(3^d*u) < 2^k*q))
    (hnomixed : ¬(∃ w : List ℕ, w.head? = some 1 ∧ (∃ a ∈ w, 3 ≤ a) ∧
      (∀ a : ℕ, a ∈ w → 0 < a) ∧
      let y := ordCompl[2] (3^k*q-1)
      let B := 3^w.length*y+syracuseAffineConstant w
      B % 2^(w.sum+1) = 2^w.sum ∧ B < 2^w.sum*(2^k*q-1)))
    (hnoprogression : ¬(∃ a b : ℕ, 2 ≤ a ∧ 0 < b ∧ a ≠ b ∧
      let y := ordCompl[2] (3^k*q-1)
      let P := 2^(a+b+1)
      let r := y%P
      List.ofFn (fun i : Fin 2 => (3*syracuseStep^[i.val] r+1).factorization 2) = [a,b] ∧
      syracuseStep^[2] r + 18*(y/P) < 2^k*q-1))
    (hcert : syracuseAffineCertificate 256 ((2^k*q-1) % 2 ^ 256) = false) :
    ∃ t : ℕ, syracuseStep^[t] (ordCompl[2] (3^k*q-1)) < 2^k*q-1 := by
  by_cases hc : syracuseAffineCertificate 512 ((2^k*q-1) % 2 ^ 512) = true
  · exact syracuse_survivor_descent_of_affine_certificate 512 k q (by omega) hq hsurvives hc
  by_cases hb : ∃ t : ℕ, syracuseStep^[t] (ordCompl[2] (3^k*q-1)) < 1241513984
  · obtain ⟨t, ht⟩ := hb
    have strip (m : ℕ) (hm : m ≠ 0) (h3 : ¬3 ∣ m) :
        0 < ordCompl[2] m ∧ ¬2 ∣ ordCompl[2] m ∧ ¬3 ∣ ordCompl[2] m :=
      ⟨Nat.ordCompl_pos 2 hm, Nat.not_dvd_ordCompl Nat.prime_two hm,
        fun hd => h3 (hd.trans (Nat.ordCompl_dvd m 2))⟩
    have hstart : ∀ j : ℕ,
        let z := syracuseStep^[j] (ordCompl[2] (3^k*q-1))
        0 < z ∧ ¬2 ∣ z ∧ ¬3 ∣ z := by
      intro j
      cases j with
      | zero =>
        rw [Function.iterate_zero_apply]
        obtain ⟨l, rfl⟩ : ∃ l : ℕ, k = l + 1 := ⟨k - 1, by omega⟩
        rw [pow_succ]
        have hp : 0 < (3 : ℕ)^l * q := Nat.mul_pos (Nat.pow_pos (by decide)) hq
        rw [show (3 : ℕ)^l * 3 * q = 3 * (3 ^ l * q) by ac_rfl]
        exact strip _ (by omega) (by omega)
      | succ j =>
        rw [Function.iterate_succ_apply']
        exact strip _ (by omega) (by omega)
    obtain ⟨hz, h2, h3⟩ := hstart t
    obtain ⟨u, hu⟩ := syracuse_coprime_to_six_reaches_one_below_1241513984 _ hz ht h2 h3
    refine ⟨u + t, ?_⟩
    rw [Function.iterate_add_apply, hu]
    have hkpow : 2 ^ 4 ≤ (2 : ℕ)^k := Nat.pow_le_pow_right (by decide) hk
    have hmul := Nat.mul_le_mul_right q hkpow
    omega
  · exact syracuse_survivor_descent_outside_cert512_and_finite_basin k q hk hq hodd
      hsurvives hmiss houtside hnocert hnomixed hnoprogression hcert
      (Bool.eq_false_iff.mpr hc)
      (fun t => Nat.le_of_not_gt (fun h => hb ⟨t, h⟩))
