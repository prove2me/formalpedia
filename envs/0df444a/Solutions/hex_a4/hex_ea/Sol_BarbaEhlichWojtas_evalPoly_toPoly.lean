-- Prove2me | solution 1 for BarbaEhlichWojtas.evalPoly_toPoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:51:33.669271+00:00
-- url     : https://prove2.me/submissions/ac8aa476-5265-4e11-ad44-cd81f9d48373

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J
import Theorems.hex_50.hex_7f.Thm_BarbaEhlichWojtas_evalPoly_addPoly
import Theorems.hex_e1.hex_a1.Thm_BarbaEhlichWojtas_evalPoly_mulPoly
import Theorems.hex_08.hex_57.Thm_BarbaEhlichWojtas_evalPoly_negPoly
import Theorems.hex_58.hex_8b.Thm_BarbaEhlichWojtas_evalPoly_powPoly
import Theorems.hex_25.hex_17.Thm_BarbaEhlichWojtas_zEval_of_zIsZero
import Theorems.hex_24.hex_70.Thm_BarbaEhlichWojtas_zEval_zOfInt
import Theorems.hex_db.hex_fe.Thm_BarbaEhlichWojtas_zEval_zOfNat

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (env : Nat → Int) (h3 : ∀ i ≥ 4, env i = env 3) (e : PExpr) :
    evalPoly env (toPoly e) = e.eval env := by
  induction e with
  | const c =>
    simp only [toPoly, PExpr.eval]
    split
    · rename_i hzero
      have hc : c = 0 := by
        have h1 := zEval_of_zIsZero hzero
        rw [zEval_zOfInt] at h1; exact h1
      simp [evalPoly, hc]
    · simp [evalPoly, evalMon, monOne, zEval_zOfInt]
  | var i =>
    cases i with
    | zero => simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one]
    | succ i1 =>
      cases i1 with
      | zero => simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one]
      | succ i2 =>
        cases i2 with
        | zero => simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one]
        | succ i3 =>
          cases i3 with
          | zero => simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one]
          | succ i4 =>
            have hi' := h3 (i4 + 4) (by omega)
            simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one, hi']
  | add a b iha ihb => simp [toPoly, PExpr.eval, evalPoly_addPoly, iha, ihb]
  | sub a b iha ihb =>
    simp [toPoly, PExpr.eval, evalPoly_addPoly, evalPoly_negPoly, iha, ihb]
    omega
  | neg a iha => simp [toPoly, PExpr.eval, evalPoly_negPoly, iha]
  | mul a b iha ihb => simp [toPoly, PExpr.eval, evalPoly_mulPoly, iha, ihb]
  | pow a n iha => simp [toPoly, PExpr.eval, evalPoly_powPoly, iha]
