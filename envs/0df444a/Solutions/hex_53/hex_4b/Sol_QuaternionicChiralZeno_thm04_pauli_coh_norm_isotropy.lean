-- Prove2me | solution 1 for QuaternionicChiralZeno.thm04_pauli_coh_norm_isotropy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:52:41.422716+00:00
-- url     : https://prove2.me/submissions/ab3eb833-58df-401f-8119-bf7b3c84dc9b

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (gx gy gz hx hy hz : Int) :
    let alpha2 := 4 * (hx * hx * (gy - gz) * (gy - gz)
                     + hy * hy * (gz - gx) * (gz - gx)
                     + hz * hz * (gx - gy) * (gx - gy))
    (pauliM01_coh gx gy gz hx hy hz).norm2 = alpha2 ∧
    (pauliM02_coh gx gy gz hx hy hz).norm2 = alpha2 ∧
    (pauliM12_coh gx gy gz hx hy hz).norm2 = alpha2 := by
  simp only [Quat.norm2, pauliM01_coh, pauliM02_coh, pauliM12_coh]
  refine ⟨by grind, by grind, by grind⟩
