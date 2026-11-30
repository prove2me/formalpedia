-- Prove2me | solution 1 for dusart_theta_mesh_generic_group384
-- status  : ACCEPTED   (prove)
-- author  : @abcdefg
-- created : 2026-10-17T01:56:09.659158+00:00
-- url     : https://prove2.me/submissions/26652c8c-7d09-4514-8b98-7606d2442e9e

import Definitions.hex_8d.hex_15.Def_dusart_mesh_upper_group384
theorem solution : DusartNumeric.GenericSpec 4831174912 4847952128 4831110639262732 4847887387032017 := DusartFinitePlain.g384
