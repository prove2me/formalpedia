-- Prove2me | solution 1 for QuaternionicChiralZeno.thm05_pauli_moore_cubic_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:53:14.592213+00:00
-- url     : https://prove2.me/submissions/792317f5-a915-43ed-bfad-4ddfebc1bc30

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (gx gy gz hx hy hz k : Int) :
    pauliMooreDet gx gy gz hx hy hz k =
      32 * (pauliC3 gx gy gz * k * k * k
          + pauliC2 gx gy gz * k * k
          + pauliC1 gx gy gz hx hy hz * k
          + pauliC0 gx gy gz hx hy hz) := by
  simp only [pauliMooreDet, mooreDet3, pauliM00, pauliM11, pauliM22,
    pauliM01, pauliM02, pauliM12, Quat.mul, Quat.conj, Quat.norm2,
    pauliC3, pauliC2, pauliC1, pauliC0]
  grind
