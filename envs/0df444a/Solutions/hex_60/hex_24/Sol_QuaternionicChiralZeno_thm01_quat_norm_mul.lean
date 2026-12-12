-- Prove2me | solution 1 for QuaternionicChiralZeno.thm01_quat_norm_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:51:51.759871+00:00
-- url     : https://prove2.me/submissions/5eccc836-0de7-4a8e-b9f0-f20cb60f1a7b

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (a b : Quat) :
    (a.mul b).norm2 = a.norm2 * b.norm2 := by
  cases a; cases b
  simp only [Quat.mul, Quat.norm2]
  grind
