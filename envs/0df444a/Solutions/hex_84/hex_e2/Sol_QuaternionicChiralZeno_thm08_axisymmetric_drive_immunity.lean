-- Prove2me | solution 1 for QuaternionicChiralZeno.thm08_axisymmetric_drive_immunity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:54:04.027106+00:00
-- url     : https://prove2.me/submissions/efc69ea3-262e-4068-b7c5-43040f51cf4a

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2
import Theorems.hex_b6.hex_56.Thm_QuaternionicChiralZeno_thm05_pauli_moore_cubic_exact

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (gx gp hx k : Int) :
    pauliMooreDet gx gp gp hx 0 0 k = pauliMooreDet gx gp gp 0 0 0 k := by
  rw [thm05_pauli_moore_cubic_exact, thm05_pauli_moore_cubic_exact]
  simp only [pauliC3, pauliC2, pauliC1, pauliC0]
  grind
