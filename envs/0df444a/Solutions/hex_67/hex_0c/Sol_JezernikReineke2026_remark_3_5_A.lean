-- Prove2me | solution 1 for JezernikReineke2026.remark_3_5_A
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:11:25.355188+00:00
-- url     : https://prove2.me/submissions/6d32b553-845f-4c44-a2f2-9122b1769a8b

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib
open JezernikReineke2026

open Module Filter Topology

theorem solution (k : ℕ) (d : ℕ) (hd : 1 ≤ d)
    (hA : 1 / Real.sqrt d ≤ Int.fract (epsOpt k * d)) :
    Real.sqrt d ≤ (d : ℝ) * Int.fract (epsOpt k * d) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
  have h1 : (d:ℝ) * (1 / Real.sqrt d) = Real.sqrt d := by
    field_simp; linarith
  calc Real.sqrt d = (d:ℝ) * (1 / Real.sqrt d) := h1.symm
    _ ≤ (d:ℝ) * Int.fract (epsOpt k * d) := mul_le_mul_of_nonneg_left hA hd0.le


