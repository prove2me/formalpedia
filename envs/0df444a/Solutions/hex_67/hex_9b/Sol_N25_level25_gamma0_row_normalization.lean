-- Prove2me | solution 1 for N25.level25_gamma0_row_normalization
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:39:26.116081+00:00
-- url     : https://prove2.me/submissions/590680c4-ec33-48b3-a1e9-7a287a45d201

import Mathlib
import Definitions.hex_c1.hex_33.Def_N25

set_option autoImplicit false

namespace N25

/-- Finite unit-normalized primitive-row orbit data at level twenty-five. -/
theorem _root_.solution :
    let R := ZMod 25 × ZMod 25
    let primitive : R → Prop := fun r => r.1.val % 5 ≠ 0 ∨ r.2.val % 5 ≠ 0
    let normal : R → R := fun r =>
      if r.1.val % 5 ≠ 0 then (1,r.1⁻¹*r.2) else (r.2⁻¹*r.1,1)
    let code : R → ℕ := fun r => r.1.val + 25*r.2.val
    ∀ r : R, primitive r →
      (∃ u : (ZMod 25)ˣ, ((u:ZMod 25)*r.1,(u:ZMod 25)*r.2) = normal r) ∧
      primitive (normal r) ∧ normal (normal r) = normal r := by
  decide +kernel

end N25
