-- Prove2me | solution 1 for YM210.rump_neumann_and_richardson_algebra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:36:56.533909+00:00
-- url     : https://prove2.me/submissions/7f148114-b34b-403c-a5f9-74a94fe146ca

import Definitions.hex_b1.hex_07.Def_Core_88N8AJ
import Theorems.hex_a3.hex_35.Thm_YM210_add_assoc_p
import Theorems.hex_28.hex_81.Thm_YM210_add_mul_p
import Theorems.hex_8e.hex_80.Thm_YM210_mul_add_p
import Theorems.hex_5e.hex_e2.Thm_YM210_mul_assoc_p
import Theorems.hex_e9.hex_cc.Thm_YM210_mul_comm_p
import Theorems.hex_2a.hex_93.Thm_YM210_one_mul_p

open YM210

theorem solution
    (c e rem pq dR pR : Nat) :
    (4 * (4 * c + e) = 3 * (4 * c) + 4 * (c + e)) ∧
    (2 * 2 = 4) ∧
    (rem * dR + pq * dR = (rem + pq) * dR) ∧
    (dR * ((rem + pq) * pR) = pR * ((rem + pq) * dR)) :=
  ⟨Eq.trans (mul_add_p 4 (4 * c) e)
     (Eq.trans
       (congrArg (· + 4 * e)
         (Eq.trans (add_mul_p 3 1 (4 * c))
           (congrArg (3 * (4 * c) + ·) (one_mul_p (4 * c)))))
       (Eq.trans (add_assoc_p (3 * (4 * c)) (4 * c) (4 * e))
         (congrArg (3 * (4 * c) + ·) (mul_add_p 4 c e).symm))),
   rfl,
   (add_mul_p rem pq dR).symm,
   Eq.trans (mul_assoc_p dR (rem + pq) pR).symm
     (Eq.trans (congrArg (· * pR) (mul_comm_p dR (rem + pq)))
       (mul_comm_p ((rem + pq) * dR) pR))⟩
