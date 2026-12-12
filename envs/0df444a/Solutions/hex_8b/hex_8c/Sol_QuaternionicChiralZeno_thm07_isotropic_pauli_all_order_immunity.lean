-- Prove2me | solution 1 for QuaternionicChiralZeno.thm07_isotropic_pauli_all_order_immunity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:53:47.533977+00:00
-- url     : https://prove2.me/submissions/4ff7fe4e-9710-4083-85aa-84705502baf6

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2
import Theorems.hex_b6.hex_56.Thm_QuaternionicChiralZeno_thm05_pauli_moore_cubic_exact

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (g hx hy hz k : Int) :
    pauliMooreDet g g g hx hy hz k = -32 * g * g * g * (k - 3 * g) * (k - 6 * g) * (k - 6 * g) := by
  rw [thm05_pauli_moore_cubic_exact]
  simp only [pauliC3, pauliC2, pauliC1, pauliC0]
  grind
