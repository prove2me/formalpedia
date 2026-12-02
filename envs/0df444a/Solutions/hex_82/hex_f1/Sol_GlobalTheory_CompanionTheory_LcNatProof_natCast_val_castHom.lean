-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LcNatProof.natCast_val_castHom
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:06:02.987847+00:00
-- url     : https://prove2.me/submissions/ec3ee1f0-7847-4b1a-a808-12a3c042dda8

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Nat
set_option autoImplicit false

theorem solution {R : Type} [CommRing R] (l n : ℕ) [NeZero (l ^ n)]
    [NeZero (l ^ (n + 1))] (h : (l : R) ^ n = 0) (a : ZMod (l ^ (n + 1))) :
    (((ZMod.castHom (pow_dvd_pow l n.le_succ) (ZMod (l ^ n))) a).val : R) =
      (a.val : R) := by
  have ha : (ZMod.castHom (pow_dvd_pow l n.le_succ) (ZMod (l ^ n))) a =
      (a.val : ZMod (l ^ n)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    exact map_natCast _ _
  rw [ha, ZMod.val_natCast]
  have hc : ((l ^ n : ℕ) : R) = 0 := by simpa only [Nat.cast_pow] using h
  have hd := congrArg (fun m : ℕ => (m : R)) (Nat.mod_add_div a.val (l ^ n))
  simpa only [Nat.cast_add, Nat.cast_mul, hc, zero_mul, add_zero] using hd
