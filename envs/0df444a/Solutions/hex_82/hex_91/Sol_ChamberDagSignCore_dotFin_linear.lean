-- Prove2me | solution 1 for ChamberDagSignCore.dotFin_linear
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:52:25.874643+00:00
-- url     : https://prove2.me/submissions/7a47d4dc-e2e4-47df-8e61-d0f01384a7ee

import Definitions.hex_59.hex_a2.Def_ChamberDagSignCore_96DTVT

open ChamberDagSignCore

theorem solution {d : Nat} (a x y : Fin d → Int) (l1 l2 : Int) :
    dotFin a (fun i => l1 * x i + l2 * y i) = l1 * dotFin a x + l2 * dotFin a y := by
  induction d with
  | zero =>
    unfold dotFin
    simp
  | succ d ih =>
    unfold dotFin
    rw [ih (fun i => a i.castSucc) (fun i => x i.castSucc) (fun i => y i.castSucc)]
    have hlast : a (Fin.last d) * (l1 * x (Fin.last d) + l2 * y (Fin.last d)) =
        l1 * (a (Fin.last d) * x (Fin.last d)) + l2 * (a (Fin.last d) * y (Fin.last d)) := by
      rw [Int.mul_add]
      have t1 : a (Fin.last d) * (l1 * x (Fin.last d)) = l1 * (a (Fin.last d) * x (Fin.last d)) := by
        rw [← Int.mul_assoc, Int.mul_comm (a (Fin.last d)) l1, Int.mul_assoc]
      have t2 : a (Fin.last d) * (l2 * y (Fin.last d)) = l2 * (a (Fin.last d) * y (Fin.last d)) := by
        rw [← Int.mul_assoc, Int.mul_comm (a (Fin.last d)) l2, Int.mul_assoc]
      rw [t1, t2]
    rw [hlast, Int.mul_add, Int.mul_add]
    omega
