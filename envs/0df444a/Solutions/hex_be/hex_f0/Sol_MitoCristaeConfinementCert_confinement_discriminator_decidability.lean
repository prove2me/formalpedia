-- Prove2me | solution 1 for MitoCristaeConfinementCert.confinement_discriminator_decidability
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:41:40.569964+00:00
-- url     : https://prove2.me/submissions/0b24c380-443f-4136-9f44-d8003b82c0a2

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem solution :
    25 * 6390784 > 4 * 38155329 /\
    39 * 30 < 1188 /\
    71 * 71 < 87 * 87 /\
    88 * 2 > 35 * 5 := by
  exact ⟨by omega, by omega, by omega, by omega⟩
