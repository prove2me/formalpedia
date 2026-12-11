-- Prove2me | solution 2 for DiamondRigidity.pillar_b_case2_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:45:46.209821+00:00
-- url     : https://prove2.me/submissions/7d93c0da-7850-4a97-b019-511545ba3e99

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution (n w t c_hit a_in x_ext f1_plus_a fsize : Nat)
    (hf1a : f1_plus_a + w ≥ n + 1)
    (hchit_le : c_hit ≤ t)
    (hain_le : a_in ≤ 1)
    (hx1 : x_ext ≥ 1)
    (hx2 : c_hit = t → x_ext ≥ 2)
    (hf : fsize + c_hit + a_in ≥ f1_plus_a + w + t + x_ext) :
    fsize ≥ n + 2 := by
  cases Nat.decEq c_hit t with
  | isTrue heq =>
    have hx := hx2 heq
    subst heq
    have h1 : fsize + c_hit + a_in ≥ n + 1 + c_hit + 2 :=
      Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right hf1a c_hit) hx) hf
    have h2 : fsize + c_hit + 1 ≥ n + 1 + c_hit + 2 :=
      Nat.le_trans h1 (Nat.add_le_add_left hain_le (fsize + c_hit))
    omega
  | isFalse hne =>
    have hlt : c_hit + 1 ≤ t := Nat.lt_of_le_of_ne hchit_le hne
    have h1 : fsize + c_hit + 1 ≥ f1_plus_a + w + t + x_ext :=
      Nat.le_trans hf (Nat.add_le_add_left hain_le (fsize + c_hit))
    have h2 : f1_plus_a + w + t + x_ext ≥ (n + 1) + (c_hit + 1) + 1 :=
      Nat.add_le_add (Nat.add_le_add hf1a hlt) hx1
    have h3 : fsize + c_hit + 1 ≥ n + 1 + (c_hit + 1) + 1 := Nat.le_trans h2 h1
    omega
