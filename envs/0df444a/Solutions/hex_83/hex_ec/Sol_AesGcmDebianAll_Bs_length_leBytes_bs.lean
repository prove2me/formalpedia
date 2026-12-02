-- Prove2me | solution 1 for AesGcmDebianAll.Bs.length_leBytes_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:35.96739+00:00
-- url     : https://prove2.me/submissions/843e78cd-2520-451e-9ea1-4920a8685dc0

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathBits
/-! # Bit-level behaviour of the vector operations of `Defs.lean` -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

/-! ## `vtbl` -/

/-! ## `vext`, `vushr`, `vshl`, `rep8` -/

/-! ## `vOfBytes`, `rv32`, `vcmtst`, `leBytes` -/

theorem length_leBytes_bs_oai (v : BitVec 128) : (leBytes 16 v).length = 16 := by
  simp [leBytes]

/-! ## Byte lists -/

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.length_leBytes_bs_oai := @AesGcmDebianAll.Bs.length_leBytes_bs_oai
