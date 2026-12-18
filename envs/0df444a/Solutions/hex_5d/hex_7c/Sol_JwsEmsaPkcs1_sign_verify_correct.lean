-- Prove2me | solution 1 for JwsEmsaPkcs1.sign_verify_correct
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T21:16:49.126373+00:00
-- url     : https://prove2.me/submissions/209582c9-4c48-494a-999a-fb777556e730

import Mathlib
import Definitions.hex_00.hex_9a.Def_JwsEmsaPkcs1

namespace JwsEmsaPkcs1

theorem foldl_os2ip (a : ℕ) (B : List UInt8) :
    B.foldl (fun acc b => acc * 256 + b.toNat) a = a * 256 ^ B.length + os2ip B := by
  induction B generalizing a with
  | nil => simp [os2ip]
  | cons b B ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    have : os2ip (b :: B) = b.toNat * 256 ^ B.length + os2ip B := by
      unfold os2ip
      simp only [List.foldl_cons]
      rw [ih]; simp [os2ip]
    rw [this]; ring

theorem os2ip_append (A B : List UInt8) :
    os2ip (A ++ B) = os2ip A * 256 ^ B.length + os2ip B := by
  unfold os2ip
  rw [List.foldl_append, foldl_os2ip]; rfl

theorem os2ip_lt (X : List UInt8) : os2ip X < 256 ^ X.length := by
  induction X using List.reverseRecOn with
  | nil => simp [os2ip]
  | append_singleton A b ih =>
    rw [os2ip_append]
    have hb : b.toNat < 256 := b.toNat_lt
    have : os2ip [b] = b.toNat := by simp [os2ip]
    rw [this]; simp only [List.length_append, List.length_singleton, pow_succ]
    nlinarith

theorem os2ip_nil_cons_zero (X : List UInt8) : os2ip ((0 : UInt8) :: X) = os2ip X := by
  have := os2ip_append [(0 : UInt8)] X
  simpa [os2ip] using this

theorem digits256_length (k x : ℕ) : (digits256 k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [digits256, ih]

theorem os2ip_digits256 (k x : ℕ) : os2ip (digits256 k x) = x % 256 ^ k := by
  induction k generalizing x with
  | zero => simp [digits256, os2ip, Nat.mod_one]
  | succ k ih =>
    rw [digits256, os2ip_append, ih]
    have : os2ip [UInt8.ofNat (x % 256)] = x % 256 := by
      simp [os2ip]
    rw [this]; simp only [List.length_singleton, pow_one]
    rw [pow_succ', Nat.mod_mul]
    ring

theorem digits256_os2ip (X : List UInt8) : digits256 X.length (os2ip X) = X := by
  induction X using List.reverseRecOn with
  | nil => rfl
  | append_singleton A b ih =>
    rw [os2ip_append]
    have : os2ip [b] = b.toNat := by simp [os2ip]
    rw [this]
    simp only [List.length_append, List.length_singleton, pow_one]
    rw [digits256]
    have hb : b.toNat < 256 := b.toNat_lt
    have h1 : (os2ip A * 256 + b.toNat) / 256 = os2ip A := by omega
    have h2 : (os2ip A * 256 + b.toNat) % 256 = b.toNat := by omega
    rw [h1, h2, ih]; simp

theorem encode_head (Hash : List UInt8 → List UInt8) (tooLong : List UInt8 → Bool)
    (pfx : List UInt8) (M : List UInt8) (emLen : ℕ) (EM : List UInt8)
    (h : encode Hash tooLong pfx M emLen = some EM) :
    EM.length = emLen ∧ ∃ rest, EM = (0x00 : UInt8) :: rest := by
  unfold encode encodeDigest at h
  by_cases h1 : tooLong M = true
  · rw [if_pos h1] at h; cases h
  · rw [if_neg h1] at h
    by_cases h2 : emLen < (pfx ++ Hash M).length + 11
    · rw [if_pos h2] at h; cases h
    · rw [if_neg h2] at h
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨?_, _, rfl⟩
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      simp only [List.length_append] at h2
      omega

theorem encode_lt (Hash : List UInt8 → List UInt8) (tooLong : List UInt8 → Bool)
    (pfx : List UInt8) (M : List UInt8) (emLen : ℕ) (EM : List UInt8)
    (h : encode Hash tooLong pfx M emLen = some EM) (n : ℕ) (hn : 256 ^ (emLen - 1) ≤ n) :
    os2ip EM < n := by
  obtain ⟨hlen, rest, hrest⟩ := encode_head Hash tooLong pfx M emLen EM h
  have hl : rest.length = emLen - 1 := by
    rw [hrest] at hlen; simp at hlen; omega
  have := os2ip_lt rest
  rw [hrest, os2ip_nil_cons_zero]
  rw [hl] at this
  exact lt_of_lt_of_le this hn

/-- R2: Fermat on a nonzero residue, zero handled separately. -/
theorem pow_one_add_mul_modEq (r : ℕ) (hr : r.Prime) (x k : ℕ) :
    x ^ (1 + k * (r - 1)) ≡ x [MOD r] := by
  have : Fact r.Prime := ⟨hr⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  by_cases hx : (x : ZMod r) = 0
  · rw [hx, zero_pow]
    omega
  · rw [pow_add, pow_one, pow_mul', mul_comm]
    rw [ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]

/-- R3: the exponent form at both primes, combined by coprimality (Clark Lemma 27.1). -/
theorem pow_modEq_mul (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (x t : ℕ) :
    x ^ (1 + t * ((p - 1) * (q - 1))) ≡ x [MOD p * q] := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
  constructor
  · have := pow_one_add_mul_modEq p hp x (t * (q - 1))
    rwa [show t * (q - 1) * (p - 1) = t * ((p - 1) * (q - 1)) by ring] at this
  · have := pow_one_add_mul_modEq q hq x (t * (p - 1))
    rwa [show t * (p - 1) * (q - 1) = t * ((p - 1) * (q - 1)) by ring] at this

theorem totient_mul_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq), Nat.totient_prime hp,
    Nat.totient_prime hq]

/-- R1 and positivity: `e*d ≡ 1 (mod φ)` gives `e*d = 1 + t*φ`. -/
theorem exp_form (p q e d : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hed : Nat.ModEq (Nat.totient (p * q)) (e * d) 1) :
    0 < e ∧ 0 < d ∧ ∃ t, e * d = 1 + t * ((p - 1) * (q - 1)) := by
  rw [totient_mul_primes p q hp hq hpq] at hed
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hphi : 2 ≤ (p - 1) * (q - 1) := by
    rcases Nat.lt_or_ge 2 p with h | h
    · nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega), Nat.sub_add_cancel (show 1 ≤ q by omega)]
    · have : p = 2 := by omega
      subst this
      have : 3 ≤ q := by
        rcases Nat.lt_or_ge 2 q with h' | h'
        · omega
        · exfalso; apply hpq; omega
      simp
      omega
  have hne : e * d ≠ 0 := by
    intro h0
    rw [h0] at hed
    have := (Nat.modEq_iff_dvd' (by omega : 0 ≤ 1)).mp hed
    have h1 := Nat.le_of_dvd (by omega) this
    omega
  have hpos : 0 < e * d := Nat.pos_of_ne_zero hne
  refine ⟨Nat.pos_of_ne_zero (fun h0 => hne (by simp [h0])),
    Nat.pos_of_ne_zero (fun h0 => hne (by simp [h0])), ?_⟩
  have := (Nat.modEq_iff_dvd' (by omega : 1 ≤ e * d)).mp hed.symm
  obtain ⟨t, ht⟩ := this
  exact ⟨t, by rw [mul_comm t]; omega⟩

/-- Both RSA inverse laws on all canonical representatives (R4). -/
theorem rsa_inverse_maps (p q e d : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : 0 < e) (hd : 0 < d)
    (hed : Nat.ModEq (Nat.totient (p * q)) (e * d) 1)
    (x : ℕ) (hx : x < p * q) :
    (x ^ e % (p * q)) ^ d % (p * q) = x ∧ (x ^ d % (p * q)) ^ e % (p * q) = x := by
  obtain ⟨-, -, t, ht⟩ := exp_form p q e d hp hq hpq hed
  have key : x ^ (e * d) % (p * q) = x := by
    rw [ht]
    have := pow_modEq_mul p q hp hq hpq x t
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt hx]
  constructor
  · rw [← Nat.pow_mod, ← pow_mul]; exact key
  · rw [← Nat.pow_mod, ← pow_mul, mul_comm]; exact key

end JwsEmsaPkcs1

open JwsEmsaPkcs1

theorem solution (Hash : List UInt8 → List UInt8) (tooLong : List UInt8 → Bool)
    (pfx : List UInt8) (p q e d k : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : OctetLen (p * q) k)
    (hed : Nat.ModEq (Nat.totient (p * q)) (e * d) 1) (M : List UInt8) :
    (∀ S, sign Hash tooLong pfx (p * q) d k M = some S →
        S.length = k ∧ verify Hash tooLong pfx (p * q) e k M S = some true) ∧
    ((sign Hash tooLong pfx (p * q) d k M).isSome = true ↔
        (encode Hash tooLong pfx M k).isSome = true) := by
  obtain ⟨he, hd, -⟩ := exp_form p q e d hp hq hpq hed
  obtain ⟨hn1, hn2⟩ := hn
  have hnpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  by_cases hE : encode Hash tooLong pfx M k = none
  · have hs : sign Hash tooLong pfx (p * q) d k M = none := by simp [sign, hE]
    rw [hs, hE]
    simp
  · obtain ⟨EM, hEM⟩ := Option.ne_none_iff_exists'.mp hE
    obtain ⟨hlen, -⟩ := encode_head Hash tooLong pfx M k EM hEM
    have hm : os2ip EM < p * q := encode_lt Hash tooLong pfx M k EM hEM _ hn1
    have hmk : os2ip EM < 256 ^ k := lt_trans hm hn2
    have hround : digits256 k (os2ip EM) = EM := by
      have := digits256_os2ip EM
      rwa [hlen] at this
    have hs : (os2ip EM) ^ d % (p * q) < p * q := Nat.mod_lt _ hnpos
    have hsk : (os2ip EM) ^ d % (p * q) < 256 ^ k := lt_trans hs hn2
    have hrsa := (rsa_inverse_maps p q e d hp hq hpq he hd hed (os2ip EM) hm).2
    have hsign : sign Hash tooLong pfx (p * q) d k M =
        some (digits256 k ((os2ip EM) ^ d % (p * q))) := by
      unfold sign
      rw [hEM]
      simp only [rsasp1, if_pos hm, i2osp, if_pos hsk]
    have hver : verify Hash tooLong pfx (p * q) e k M (digits256 k ((os2ip EM) ^ d % (p * q)))
        = some true := by
      have h1 : os2ip (digits256 k ((os2ip EM) ^ d % (p * q))) = (os2ip EM) ^ d % (p * q) := by
        rw [os2ip_digits256]; exact Nat.mod_eq_of_lt hsk
      unfold verify
      rw [if_neg (by simp [digits256_length]), h1]
      simp only [rsavp1, if_pos hs, hrsa, i2osp, if_pos hmk, hround, hEM]
      simp
    constructor
    · intro S hS
      rw [hsign] at hS
      cases hS
      exact ⟨digits256_length _ _, hver⟩
    · rw [hsign, hEM]; simp
