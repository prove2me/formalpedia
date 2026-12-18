-- Prove2me | solution 1 for JwsEcdsa.verify_sign
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T20:30:37.427491+00:00
-- url     : https://prove2.me/submissions/db06854b-23e6-4e81-b08b-d4bd9e1df85e

import Mathlib
import Definitions.hex_91.hex_37.Def_JwsEcdsa

theorem solution (G : Type*) [AddCommGroup G] [Fintype G] (n : ℕ)
    (hn : Nat.Prime n) (hcard : Fintype.card G = n)
    (xr : G → ZMod n) (P : G) (hP : P ≠ 0) (e : ZMod n)
    (d : ℕ) (hd0 : 1 ≤ d) (hdn : d < n) (k : ℕ) (hk0 : 1 ≤ k) (hkn : k < n)
    (r s : ZMod n) (hsign : JwsEcdsa.sign xr P e d k = some (r, s)) :
    JwsEcdsa.verify xr P (JwsEcdsa.publicKey P d) e (r, s) := by
  have : Fact n.Prime := ⟨hn⟩
  have hk : (k : ZMod n) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  -- unpack signing
  unfold JwsEcdsa.sign at hsign
  split_ifs at hsign with hrs
  rw [Option.some.injEq, Prod.mk.injEq] at hsign
  obtain ⟨rfl, rfl⟩ := hsign
  rw [not_or] at hrs
  obtain ⟨hr, hs⟩ := hrs
  set R := JwsEcdsa.sigR xr P k with hR
  set t : ZMod n := e + R * (d : ZMod n) with ht
  have hS : JwsEcdsa.sigS xr P e d k = (k : ZMod n)⁻¹ * t := rfl
  have ht0 : t ≠ 0 := by
    intro h; apply hs; rw [hS, h, mul_zero]
  -- the scalar identity in ZMod n: u + v * d = k
  have hscalar : (((e * (JwsEcdsa.sigS xr P e d k)⁻¹).val
      + (R * (JwsEcdsa.sigS xr P e d k)⁻¹).val * d : ℕ) : ZMod n) = (k : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hS, mul_inv, inv_inv]
    field_simp
    rfl
  -- P has order exactly n
  have hP0 : n • P = 0 := by rw [← hcard]; exact card_nsmul_eq_zero
  have hord : addOrderOf P = n := addOrderOf_eq_prime hP0 hP
  have hmod : ∀ a b : ℕ, (a : ZMod n) = (b : ZMod n) → a • P = b • P := by
    intro a b hab
    rw [← mod_addOrderOf_nsmul (x := P) (n := a), ← mod_addOrderOf_nsmul (x := P) (n := b), hord]
    rw [(ZMod.natCast_eq_natCast_iff a b n).1 hab]
  -- the verification point equals k * P
  have hpt : JwsEcdsa.verifyPoint P (JwsEcdsa.publicKey P d) e R
      (JwsEcdsa.sigS xr P e d k) = k • P := by
    unfold JwsEcdsa.verifyPoint JwsEcdsa.publicKey
    rw [smul_smul, ← add_nsmul]
    exact hmod _ _ hscalar
  -- k * P is not the identity
  have hkP : k • P ≠ 0 := by
    intro h
    have := (addOrderOf_dvd_iff_nsmul_eq_zero).2 h
    rw [hord] at this
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  refine ⟨hr, hs, ?_, ?_⟩
  · simp only [] 
    rw [hpt]; exact hkP
  · simp only []
    rw [hpt]; rfl
