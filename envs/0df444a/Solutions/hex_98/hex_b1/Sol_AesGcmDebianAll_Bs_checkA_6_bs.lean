-- Prove2me | solution 1 for AesGcmDebianAll.Bs.checkA_6_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T09:13:22.072514+00:00
-- url     : https://prove2.me/submissions/5603d5d7-899f-4c54-a5a4-6978c726ea40

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2e.hex_79.Def_BsD003

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathA
/-! # `layerA_pf`: round-0 key, `TBL` with M0SR, bit-slice -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

set_option maxRecDepth 100000 in
theorem checkA_6_bs_oai : checkAj 6 = true := by decide +kernel

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.checkA_6_bs_oai := @AesGcmDebianAll.Bs.checkA_6_bs_oai
