-- Prove2me | solution 1 for SU2Migdal.pEval_deriv2_mulX
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:14:28.501058+00:00
-- url     : https://prove2.me/submissions/34f23c63-4b68-4b24-b7c7-d4bd18d325e8

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN
import Theorems.hex_36.hex_ab.Thm_SU2Migdal_pDerivAux_add
import Theorems.hex_8a.hex_69.Thm_SU2Migdal_pDerivAux_shift
import Theorems.hex_63.hex_d1.Thm_SU2Migdal_pEval_add
import Theorems.hex_1a.hex_52.Thm_SU2Migdal_pEval_deriv_mulX

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (p : Poly) (w : Int) :
    pEval (pDeriv (pDeriv (pMulX p))) w =
      2 * pEval (pDeriv p) w + w * pEval (pDeriv (pDeriv p)) w := by
  cases p with
  | nil => simp [pMulX, pDeriv, pDerivAux, pEval]
  | cons a ps =>
    have h1 : pDeriv (pMulX (a :: ps)) = a :: pAdd ps (pDerivAux 1 ps) := by
      simp only [pMulX, pDeriv, pDerivAux, Int.one_mul]
      rw [pDerivAux_shift 1 ps]
    rw [h1]
    simp only [pDeriv, pDerivAux_add, pEval_add]
    have h2 := pEval_deriv_mulX (pDerivAux 1 ps) w
    simp only [pMulX, pDeriv] at h2
    have h3 : pEval (pDerivAux 1 (pDerivAux 1 ps)) w =
        pEval (pDerivAux 1 ps) w + w * pEval (pDeriv (pDerivAux 1 ps)) w := h2
    grind
