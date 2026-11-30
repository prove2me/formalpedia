-- Prove2me | solution 1 for BookProof.ChapterGaugeMechanicsCharge.bilinear_commutes_chargeQ
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T07:35:21.853268+00:00
-- url     : https://prove2.me/submissions/7799386d-aa74-41f1-80af-7374f2006b57

-- Generated from ChapterGaugeMechanicsCharge.lean — solution of BookProof.ChapterGaugeMechanicsCharge.bilinear_commutes_chargeQ
import Mathlib
import Definitions.hex_0e.hex_e1.Def_ChapterGaugeMechanicsCharge
import Theorems.hex_ea.hex_fa.Thm_BookProof_ChapterGaugeMechanicsCharge_chargeQ_eq_euler
import Theorems.hex_49.hex_1c.Thm_BookProof_ChapterGaugeMechanicsCharge_euler_comm_bilinear
open BookProof.ChapterGaugeMechanicsCharge





open MvPolynomial

set_option maxHeartbeats 1000000 in
theorem solution (j k : Fin 2) (p : P) :
    chargeQ (X j * pderiv k p) = X j * pderiv k (chargeQ p) := by

  rw [chargeQ_eq_euler, chargeQ_eq_euler, euler_comm_bilinear j k p]
  simp only [map_add, Derivation.map_smul_of_tower, smul_add, mul_add,
    mul_smul_comm]
