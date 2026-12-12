-- Prove2me | solution 1 for WignerRenyiHermite.evalPoly_insertTerm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:26:16.977752+00:00
-- url     : https://prove2.me/submissions/e9a6052a-503e-41e1-ae64-9154dd904faf

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_1e.hex_90.Thm_WignerRenyiHermite_cmpMon_eq
import Theorems.hex_4d.hex_67.Thm_WignerRenyiHermite_zEval_of_zIsZero
import Theorems.hex_11.hex_60.Thm_WignerRenyiHermite_zEval_zAdd
import Theorems.hex_07.hex_58.Thm_WignerRenyiHermite_zEval_zNorm

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (env : Nat → Int) (m : Mon) (c : ZPair) (q : Poly) :
    evalPoly env (insertTerm m c q) = zEval c * evalMon env m + evalPoly env q := by
  induction q with
  | nil =>
    simp only [insertTerm]
    split
    · rename_i hz
      simp [evalPoly, zEval_of_zIsZero hz]
    · simp [evalPoly, zEval_zNorm]
  | cons hd qs ih =>
    rcases hd with ⟨m2, c2⟩
    simp only [insertTerm]
    cases hcmp : cmpMon m m2 <;> simp only []
    · split
      · rename_i hz
        simp [evalPoly, zEval_of_zIsZero hz]
      · simp [evalPoly, zEval_zNorm]
    · have hm : m = m2 := cmpMon_eq hcmp
      rw [hm]
      split
      · rename_i hz
        have hs0 : zEval c + zEval c2 = 0 := by
          have h1 := zEval_of_zIsZero hz
          rw [zEval_zNorm, zEval_zAdd] at h1
          exact h1
        have hpair : zEval c * evalMon env m2 + zEval c2 * evalMon env m2 = 0 := by
          rw [← Int.add_mul, hs0, Int.zero_mul]
        simp only [evalPoly]
        omega
      · simp only [evalPoly, zEval_zNorm, zEval_zAdd, Int.add_mul]
        omega
    · simp only [evalPoly, ih]
      omega
