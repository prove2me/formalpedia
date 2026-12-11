-- Prove2me | solution 1 for SU2Migdal.chebU_companions
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:15:35.764377+00:00
-- url     : https://prove2.me/submissions/0a587a5e-d31b-4899-bf82-139b78cb5f32

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN
import Theorems.hex_cf.hex_b7.Thm_SU2Migdal_chebU_deriv_succ2
import Theorems.hex_50.hex_12.Thm_SU2Migdal_chebU_eval_succ2

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (n : Nat) (w : Int) :
    ((1 - w * w) * pEval (pDeriv (chebU (n + 1))) w =
      -((n : Int) + 1) * w * pEval (chebU (n + 1)) w + ((n : Int) + 2) * pEval (chebU n) w)
    ∧
    ((1 - w * w) * pEval (pDeriv (chebU n)) w =
      ((n : Int) + 2) * w * pEval (chebU n) w - ((n : Int) + 1) * pEval (chebU (n + 1)) w) := by
  induction n with
  | zero =>
    constructor <;> (simp [chebU, pDeriv, pDerivAux, pEval]; grind)
  | succ k ih =>
    rcases ih with ⟨h_fwd, h_rev⟩
    have h_u2 := chebU_eval_succ2 k w
    have h_du2 := chebU_deriv_succ2 k w
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hk]
    generalize pEval (chebU k) w = u0 at *
    generalize pEval (chebU (k + 1)) w = u1 at *
    generalize pEval (chebU (k + 2)) w = u2 at *
    generalize pEval (pDeriv (chebU k)) w = du0 at *
    generalize pEval (pDeriv (chebU (k + 1))) w = du1 at *
    generalize pEval (pDeriv (chebU (k + 2))) w = du2 at *
    constructor
    · -- (1-w^2) du2 = (1-w^2)(2 u1 + 2 w du1 - du0)
      have hsub : (1 - w * w) * du2 =
          2 * (1 - w * w) * u1 + 2 * w * ((1 - w * w) * du1) - (1 - w * w) * du0 := by
        rw [h_du2]; grind
      rw [hsub, h_fwd, h_rev, h_u2]; grind
    · -- (1-w^2) du1 = -(k+1) w u1 + (k+2) u0 = (k+3) w u1 - (k+2) u2
      rw [h_fwd, h_u2]; grind
