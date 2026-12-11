-- Prove2me | solution 1 for AllRLorentzKKTHamming.r3_monotonicity_certificates
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:45:04.478806+00:00
-- url     : https://prove2.me/submissions/9a842e25-71a6-4405-83ac-48339f680bbb

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    let D0 : Int := 1250000
    let ctp : Int := 3935239
    -- dE = 2*(1 - 29/10) + 2*(ctp/D0) = (-38/10) + 2*ctp/D0 > 0!
    -- Wait: check sign of dE: 2*3935239 = 7870478 > 38*125000 = 4750000! So dE > 0!
    -- Therefore min over E0 >= 0 is at E0 = 0: d(quad)/dPhi >= (4*s0 - 2*ctp/D0)*Phi - 1!
    -- Check (116/10 - 2*ctp/D0) * (7273/10000) > 1:
    (4750000 : Int) < 2 * ctp ∧
    D0 * 10000 < (116 * 125000 - 2 * ctp) * 7273 ∧
    -- d(cM)/dPhi = (4*Phi - 1)*(2*s0 + 1) - 2*(ctp/D0)*Phi > 0 at Phi = 7273/10000:
    2 * ctp * 7273 < (4 * 7273 - 10000) * 68 * 125000 := by
  first
    | decide
    | omega
    | (intros; decide)
    | (intros; omega)
    | grind
    | (intros; simp only []; decide)
    | (simp only []; decide +kernel)
    | decide +kernel
    | (intros; grind)
