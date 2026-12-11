-- Prove2me | solution 2 for MimoFirCalibration.qPolyEq_of_aux
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:58:54.409132+00:00
-- url     : https://prove2.me/submissions/bb82fc53-711b-43f6-a541-ba44f32d3cb4

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG
import Theorems.hex_83.hex_3e.Thm_MimoFirCalibration_qEq_of_qEqb

open MimoFirCalibration

theorem solution {p q : QPoly} : ∀ (n : Nat),
    qPolyEqbAux p q n = true → ∀ k < n, qEq (qPolyCoeffAt p k) (qPolyCoeffAt q k)
  | 0, _, _, hk => by omega
  | n + 1, h, k, hk => by
      unfold qPolyEqbAux at h
      rw [Bool.and_eq_true] at h
      by_cases heq : k = n
      · subst heq; exact qEq_of_qEqb h.1
      · exact solution n h.2 k (by omega)
