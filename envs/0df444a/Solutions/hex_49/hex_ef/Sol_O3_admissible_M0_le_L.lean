-- Prove2me | solution 1 for O3.admissible_M0_le_L
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:51:25.900615+00:00
-- url     : https://prove2.me/submissions/11c724d9-8a89-4959-8e3c-9e640ea4a2af

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
import Theorems.hex_0e.hex_5d.Thm_O3_secantScale_le


set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (P : AdmissibleInstance d p) : P.M0 ≤ P.L := by
  have hsec := secantScale_le (p := p) (q := conjugateExponent p)
    (L := P.L) P.smooth P.secant.1
  calc
    P.M0 = lpNorm (conjugateExponent p) (P.grad P.z0 - P.grad P.x0) /
        lpNorm p (P.z0 - P.x0) := P.secant.2.2.1
    _ = secantScale p (conjugateExponent p) P.grad P.x0 P.z0 := rfl
    _ ≤ P.L := hsec
end O3
