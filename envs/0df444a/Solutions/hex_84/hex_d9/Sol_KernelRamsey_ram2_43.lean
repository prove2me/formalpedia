-- Prove2me | solution 1 for KernelRamsey.ram2_43
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T18:04:31.255461+00:00
-- url     : https://prove2.me/submissions/80e391bd-a354-494b-bbd8-40af6b78df03

import Mathlib
import Definitions.hex_78.hex_2b.Def_KernelRamsey_Ram
import Theorems.hex_eb.hex_7c.Thm_KernelRamsey_ram2_symm
import Theorems.hex_ae.hex_fa.Thm_KernelRamsey_ram2_34
open KernelRamsey Finset

theorem solution : Ram2 4 3 9 := ram2_symm ram2_34
