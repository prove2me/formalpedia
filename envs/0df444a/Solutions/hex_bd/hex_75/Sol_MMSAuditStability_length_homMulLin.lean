-- Prove2me | solution 1 for MMSAuditStability.length_homMulLin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:27:59.492276+00:00
-- url     : https://prove2.me/submissions/04459583-44bf-40e7-b656-4672462d638f

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_29.hex_ac.Thm_MMSAuditStability_length_polyAdd_eq
import Theorems.hex_27.hex_c2.Thm_MMSAuditStability_length_polyScale

open MMSAuditStability

theorem solution (A B : Int) (p : List Int) :
    (homMulLin A B p).length = p.length + 1 := by
  unfold homMulLin
  have h1 : (polyScale B p ++ [0]).length = p.length + 1 := by simp [length_polyScale]
  have h2 : (0 :: polyScale A p).length = p.length + 1 := by simp [length_polyScale]
  rw [length_polyAdd_eq _ _ (by rw [h1, h2]), h1]
