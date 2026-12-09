-- Prove2me | solution 1 for ExtComplexityCore.all_zero_of_sumFin_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:40:35.285432+00:00
-- url     : https://prove2.me/submissions/1e4c5cde-7eb1-47a1-b909-1a21316db14d

import Definitions.hex_79.hex_23.Def_ExtComplexityCore_8C4VPT
import Theorems.hex_7d.hex_b8.Thm_ExtComplexityCore_sumFin_nonneg

open ExtComplexityCore

theorem solution {r : Nat} (f : Fin r → Int)
    (hnn : ∀ k, 0 ≤ f k) (hz : sumFin f = 0) : ∀ k : Fin r, f k = 0 := by
  induction r with
  | zero => intro k; exact Fin.elim0 k
  | succ r ih =>
    unfold sumFin at hz
    have hpre_nn : 0 ≤ sumFin (fun k : Fin r => f k.castSucc) :=
      sumFin_nonneg _ (fun k => hnn k.castSucc)
    have hlast_nn := hnn (Fin.last r)
    have hpre_z : sumFin (fun k : Fin r => f k.castSucc) = 0 := by omega
    have hlast_z : f (Fin.last r) = 0 := by omega
    intro k
    by_cases hkl : k = Fin.last r
    · rw [hkl]; exact hlast_z
    · have hlt : k.val < r := by
        have hklt := k.isLt
        have hne : k.val ≠ r := by intro hv; apply hkl; apply Fin.ext; exact hv
        omega
      exact ih (fun j => f j.castSucc) (fun j => hnn j.castSucc) hpre_z ⟨k.val, hlt⟩
