-- Prove2me | solution 1 for AesGcmDebianAll.Bs.checkA_7_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T09:13:22.943787+00:00
-- url     : https://prove2.me/submissions/1bf22e95-6b74-4320-95ec-072b71a6cf0a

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
theorem checkA_7_bs_oai : checkAj 7 = true := by decide +kernel

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.checkA_7_bs_oai := @AesGcmDebianAll.Bs.checkA_7_bs_oai
