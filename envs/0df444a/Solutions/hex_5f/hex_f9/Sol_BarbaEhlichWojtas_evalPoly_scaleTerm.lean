-- Prove2me | solution 1 for BarbaEhlichWojtas.evalPoly_scaleTerm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:50:43.698038+00:00
-- url     : https://prove2.me/submissions/7d41bb12-8495-41f7-a38f-7a42c0a4d4ce

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J
import Theorems.hex_d4.hex_4f.Thm_BarbaEhlichWojtas_evalMon_mulMon
import Theorems.hex_41.hex_40.Thm_BarbaEhlichWojtas_evalPoly_insertTerm
import Theorems.hex_df.hex_5d.Thm_BarbaEhlichWojtas_mul4_swap
import Theorems.hex_43.hex_89.Thm_BarbaEhlichWojtas_zEval_zMul
import Theorems.hex_c0.hex_8a.Thm_BarbaEhlichWojtas_zEval_zNorm

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (env : Nat → Int) (m : Mon) (c : ZPair) (q : Poly) :
    evalPoly env (scaleTerm m c q) = (zEval c * evalMon env m) * evalPoly env q := by
  induction q with
  | nil => simp [scaleTerm, evalPoly]
  | cons hd qs ih =>
    rcases hd with ⟨m2, c2⟩
    simp only [scaleTerm, evalPoly_insertTerm, evalMon_mulMon, zEval_zNorm, zEval_zMul, ih, evalPoly, Int.mul_add]
    have hterm : zEval c * zEval c2 * (evalMon env m * evalMon env m2) = zEval c * evalMon env m * (zEval c2 * evalMon env m2) :=
      mul4_swap (zEval c) (evalMon env m) (zEval c2) (evalMon env m2)
    omega
