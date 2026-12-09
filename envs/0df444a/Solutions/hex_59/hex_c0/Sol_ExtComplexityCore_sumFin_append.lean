-- Prove2me | solution 1 for ExtComplexityCore.sumFin_append
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:39:44.499924+00:00
-- url     : https://prove2.me/submissions/c8221c22-9f0b-4046-8c15-ed7579c30463

import Definitions.hex_79.hex_23.Def_ExtComplexityCore_8C4VPT

open ExtComplexityCore

theorem solution {r1 r2 : Nat} (f : Fin (r1 + r2) → Int) :
    sumFin f =
      sumFin (fun k : Fin r1 => f ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right r1 r2)⟩) +
      sumFin (fun k : Fin r2 => f ⟨r1 + k.val, Nat.add_lt_add_left k.isLt r1⟩) := by
  induction r2 with
  | zero =>
    change sumFin f = sumFin (fun k : Fin r1 => f ⟨k.val, _⟩) + 0
    have hfun : (fun k : Fin r1 => f ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right r1 0)⟩) = f := by
      funext k; rfl
    rw [hfun]; omega
  | succ r2 ih =>
    have hstep := ih (fun k : Fin (r1 + r2) => f k.castSucc)
    change sumFin (fun k : Fin (r1 + r2) => f k.castSucc) + f (Fin.last (r1 + r2)) =
           sumFin (fun k : Fin r1 => f ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right r1 (r2 + 1))⟩) +
           (sumFin (fun k : Fin r2 => f ⟨r1 + k.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt k.isLt) r1⟩) +
            f ⟨r1 + r2, Nat.add_lt_add_left (Nat.lt_succ_self r2) r1⟩)
    rw [hstep]
    have h1 : (fun k : Fin r1 => f (⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right r1 r2)⟩ : Fin (r1 + r2)).castSucc) =
              (fun k : Fin r1 => f ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right r1 (r2 + 1))⟩) := rfl
    have h2 : (fun k : Fin r2 => f (⟨r1 + k.val, Nat.add_lt_add_left k.isLt r1⟩ : Fin (r1 + r2)).castSucc) =
              (fun k : Fin r2 => f ⟨r1 + k.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt k.isLt) r1⟩) := rfl
    have hlast : f (Fin.last (r1 + r2)) = f ⟨r1 + r2, Nat.add_lt_add_left (Nat.lt_succ_self r2) r1⟩ := by
      congr 1
    rw [h1, h2, hlast]
    omega
