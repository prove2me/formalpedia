-- Prove2me | solution 1 for JwsEcdsa.verify_neg_s
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T06:46:28.305502+00:00
-- url     : https://prove2.me/submissions/c3434013-910a-4a69-bb75-236945b368d8

import Mathlib
import Definitions.hex_91.hex_37.Def_JwsEcdsa

open JwsEcdsa

private lemma verifyPoint_neg_s {G : Type*} [AddCommGroup G] {n : ℕ}
    [NeZero n] [Fact n.Prime] (P Q : G) (e r s : ZMod n)
    (hn : ∀ X : G, n • X = 0) :
    verifyPoint P Q e r (-s) = -verifyPoint P Q e r s := by
  let _ : Module (ZMod n) G := AddCommGroup.zmodModule hn
  have hval (a : ZMod n) (X : G) : a.val • X = a • X := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod n) a.val X, ZMod.natCast_zmod_val]
  unfold verifyPoint
  have hinv : (-s)⁻¹ = -s⁻¹ := inv_neg (a := s)
  rw [hinv, mul_neg, mul_neg]
  simp only [hval]
  simp [neg_smul, neg_add_rev, add_comm]

private lemma verify_neg_s_of_torsion {G : Type*} [AddCommGroup G] {n : ℕ}
    [NeZero n] [Fact n.Prime] (xr : G → ZMod n) (P Q : G) (e r s : ZMod n)
    (hn : ∀ X : G, n • X = 0) (hxr : ∀ X : G, xr (-X) = xr X)
    (h : verify xr P Q e (r, s)) : verify xr P Q e (r, -s) := by
  have hp := verifyPoint_neg_s P Q e r s hn
  rcases h with ⟨hr, hs, hpoint, hx⟩
  refine ⟨hr, neg_ne_zero.mpr hs, ?_, ?_⟩
  · rw [hp]
    exact neg_ne_zero.mpr hpoint
  · rw [hp, hxr]
    exact hx

private lemma verify_neg_s_main (G : Type*) [AddCommGroup G] [Fintype G] (n : ℕ)
    (hn : Nat.Prime n) (hcard : Fintype.card G = n)
    (xr : G → ZMod n) (P Q : G) (e r s : ZMod n)
    (hxr : ∀ X : G, xr (-X) = xr X)
    (h : verify xr P Q e (r, s)) : verify xr P Q e (r, -s) := by
  let _ : Fact n.Prime := ⟨hn⟩
  let _ : NeZero n := ⟨hn.ne_zero⟩
  exact verify_neg_s_of_torsion xr P Q e r s (fun X => by
    rw [← hcard]
    exact card_nsmul_eq_zero) hxr h

theorem solution (G : Type*) [AddCommGroup G] [Fintype G] (n : ℕ)
    (hn : Nat.Prime n) (hcard : Fintype.card G = n)
    (xr : G → ZMod n) (P Q : G) (e r s : ZMod n)
    (hxr : ∀ X : G, xr (-X) = xr X)
    (h : JwsEcdsa.verify xr P Q e (r, s)) :
    JwsEcdsa.verify xr P Q e (r, -s) :=
  verify_neg_s_main G n hn hcard xr P Q e r s hxr h
