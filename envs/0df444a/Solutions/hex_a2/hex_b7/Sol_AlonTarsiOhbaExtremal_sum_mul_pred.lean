-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.sum_mul_pred
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:47:57.270135+00:00
-- url     : https://prove2.me/submissions/539b0d86-272e-40ac-8d4f-a6047d441559

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem solution (a : Nat) (ms : List Nat) (hpos : ∀ m ∈ ms, 1 ≤ m) :
    (ms.map (fun m => a * (m - 1))).sum = a * (ms.sum - ms.length) := by
  induction ms with
  | nil => simp
  | cons m tl ih =>
    have hm1 : 1 ≤ m := hpos m (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem m hx)
    have hlen : tl.length ≤ tl.sum := by
      clear ih hm1 a m hpos
      induction tl with
      | nil => simp
      | cons y ys ihy =>
        have hy : 1 ≤ y := htl y (List.mem_cons_self ..)
        have hys : ys.length ≤ ys.sum := ihy (fun z hz => htl z (List.mem_cons_of_mem y hz))
        simp only [List.length_cons, List.sum_cons]
        omega
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih htl]
    have hsub : m + tl.sum - (tl.length + 1) = (m - 1) + (tl.sum - tl.length) := by omega
    rw [hsub, Nat.mul_add]
