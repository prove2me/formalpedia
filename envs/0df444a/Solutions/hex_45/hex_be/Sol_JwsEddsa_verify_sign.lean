-- Prove2me | solution 1 for JwsEddsa.verify_sign
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T20:51:18.164032+00:00
-- url     : https://prove2.me/submissions/a3d8156a-40f4-47e3-a899-906dedb90a60

import Mathlib
import Definitions.hex_a6.hex_d8.Def_JwsEddsa

open JwsEddsa

theorem solution {G Oct : Type} [AddCommGroup G] (cd : Codec G Oct) (B : G) (L : ℕ)
    (hL : 0 < L) (hLB : L • B = 0) (s r : ℕ) (H : Oct → Oct → ℕ) :
    verifyCofactorless cd B L H (cd.enc (s • B)) (sign cd B L s r H) ∧
      ∀ c : ℕ, verifyCofactored cd B L c H (cd.enc (s • B)) (sign cd B L s r H) := by
  have heq : ∀ k : ℕ, scalarS L r k s • B = r • B + k • (s • B) := by
    intro k
    have h1 : (r + k * s) • B = scalarS L r k s • B := by
      have hdm : L * ((r + k * s) / L) + (r + k * s) % L = r + k * s := Nat.div_add_mod _ _
      calc (r + k * s) • B
          = (L * ((r + k * s) / L) + (r + k * s) % L) • B := by rw [hdm]
        _ = ((r + k * s) / L) • (L • B) + scalarS L r k s • B := by
            rw [add_nsmul, mul_nsmul]; rfl
        _ = scalarS L r k s • B := by rw [hLB, smul_zero, zero_add]
    rw [← h1, add_nsmul, mul_comm k s, mul_nsmul]
  have hlt : scalarS L r (H (cd.enc (r • B)) (cd.enc (s • B))) s < L := Nat.mod_lt _ hL
  refine ⟨⟨r • B, s • B, cd.dec_enc _, cd.dec_enc _, hlt, ?_⟩, fun c => ⟨r • B, s • B, cd.dec_enc _, cd.dec_enc _, hlt, ?_⟩⟩
  · exact heq _
  · simp only [sign]
    rw [heq, smul_add]
