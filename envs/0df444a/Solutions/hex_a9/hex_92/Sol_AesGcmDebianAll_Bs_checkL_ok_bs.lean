-- Prove2me | solution 1 for AesGcmDebianAll.Bs.checkL_ok_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:36:06.529666+00:00
-- url     : https://prove2.me/submissions/a4b73312-e3d9-44aa-8f4b-49b23bd29aca

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_97.hex_06.Def_BsD002

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathL
/-! # `layerL_pf`: un-bit-slice and the last round key -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

set_option maxRecDepth 100000 in
theorem checkL_ok_bs_oai : checkL = true := by decide +kernel

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.checkL_ok_bs_oai := @AesGcmDebianAll.Bs.checkL_ok_bs_oai
