-- Prove2me | solution 1 for MimoFirCalibration.evalQPoly_congr_of_qPolyEq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:59:27.888477+00:00
-- url     : https://prove2.me/submissions/28e994e3-02ec-4051-8a3f-cf52e2976374

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG
import Theorems.hex_80.hex_a7.Thm_MimoFirCalibration_qAdd_congr
import Theorems.hex_85.hex_2f.Thm_MimoFirCalibration_qAdd_zero
import Theorems.hex_c3.hex_5b.Thm_MimoFirCalibration_qEq_refl
import Theorems.hex_a5.hex_65.Thm_MimoFirCalibration_qEq_symm
import Theorems.hex_20.hex_9d.Thm_MimoFirCalibration_qEq_trans
import Theorems.hex_51.hex_b3.Thm_MimoFirCalibration_qMul_congr
import Theorems.hex_45.hex_20.Thm_MimoFirCalibration_qMul_zero

open MimoFirCalibration

theorem solution : ∀ (p q : QPoly), qPolyEq p q →
    ∀ x : Q, qEq (evalQPoly p x) (evalQPoly q x)
  | [], [], _, _ => qEq_refl qZero
  | [], b :: qs, h, x => by
      have h0 : qEq qZero b := h 0
      have htail : qPolyEq [] qs := fun k => h (k + 1)
      have ih := solution [] qs htail x
      show qEq qZero (qAdd b (qMul x (evalQPoly qs x)))
      have hm : qEq (qMul x (evalQPoly qs x)) qZero :=
        qEq_trans (qMul_congr (qEq_refl x) (qEq_symm ih)) (qMul_zero x)
      exact qEq_trans h0 (qEq_symm (qEq_trans (qAdd_congr (qEq_refl b) hm) (qAdd_zero b)))
  | a :: ps, [], h, x => by
      have h0 : qEq a qZero := h 0
      have htail : qPolyEq ps [] := fun k => h (k + 1)
      have ih := solution ps [] htail x
      show qEq (qAdd a (qMul x (evalQPoly ps x))) qZero
      have hm : qEq (qMul x (evalQPoly ps x)) qZero :=
        qEq_trans (qMul_congr (qEq_refl x) ih) (qMul_zero x)
      exact qEq_trans (qAdd_congr h0 hm) (qAdd_zero qZero)
  | a :: ps, b :: qs, h, x => by
      have h0 : qEq a b := h 0
      have htail : qPolyEq ps qs := fun k => h (k + 1)
      exact qAdd_congr h0 (qMul_congr (qEq_refl x) (solution ps qs htail x))
termination_by p q => p.length + q.length
