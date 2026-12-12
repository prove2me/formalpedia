-- Prove2me | solution 1 for QuaternionicChiralZeno.thm03_pauli_quaternionic_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:52:24.845607+00:00
-- url     : https://prove2.me/submissions/61024dcc-58a6-48e5-a33b-f0f5a1e886b5

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (gx gy gz hx hy hz k : Int) :
    (pauliM01_diss gz k).dot (pauliM01_coh gx gy gz hx hy hz) = 0 ∧
    (pauliM02_diss gy k).dot (pauliM02_coh gx gy gz hx hy hz) = 0 ∧
    (pauliM12_diss gx k).dot (pauliM12_coh gx gy gz hx hy hz) = 0 := by
  simp only [Quat.dot, pauliM01_diss, pauliM01_coh, pauliM02_diss, pauliM02_coh,
    pauliM12_diss, pauliM12_coh]
  refine ⟨by grind, by grind, by grind⟩
