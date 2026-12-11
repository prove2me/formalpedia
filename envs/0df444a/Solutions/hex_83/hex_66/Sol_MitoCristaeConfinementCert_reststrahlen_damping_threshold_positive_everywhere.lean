-- Prove2me | solution 1 for MitoCristaeConfinementCert.reststrahlen_damping_threshold_positive_everywhere
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:38:14.483316+00:00
-- url     : https://prove2.me/submissions/e07bcfd1-a887-4560-a3d2-270c25884465

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2
import Theorems.hex_5c.hex_87.Thm_MitoCristaeConfinementCert_damped_lorentz_exact_minimum_amgm

open MitoCristaeConfinementCert

theorem solution
    (eps_inf d_eps w0 gm x : Int)
    (heps : 0 < eps_inf) (_hd : 0 < d_eps) (hx : 0 < x)
    (hSub : d_eps * (w0 * w0) < eps_inf * (gm * (2 * w0 + gm))) :
    0 < eps_inf * (x * x + (gm * gm) * (w0 * w0 + x)) - d_eps * (w0 * w0) * x /\
    100 * 175 > 7569 := by
  have hAMGM := (damped_lorentz_exact_minimum_amgm x w0 gm).2
  have h1 : eps_inf * (gm * (2 * w0 + gm) * x) <= eps_inf * (x * x + (gm * gm) * (w0 * w0 + x)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h2 : d_eps * (w0 * w0) * x < eps_inf * (gm * (2 * w0 + gm)) * x :=
    Int.mul_lt_mul_of_pos_right hSub hx
  have hAssoc : eps_inf * (gm * (2 * w0 + gm) * x) = eps_inf * (gm * (2 * w0 + gm)) * x :=
    (Int.mul_assoc eps_inf (gm * (2 * w0 + gm)) x).symm
  rw [hAssoc] at h1
  exact ⟨by omega, by omega⟩
