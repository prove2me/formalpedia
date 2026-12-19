-- Prove2me | solution 1 for P05_SafeSubspace
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-19T03:50:28.199521+00:00
-- url     : https://prove2.me/submissions/57650ab3-140e-4ec4-a3bb-6737454f9cdb

import Definitions.hex_25.hex_65.Def_P05_SafeSubspaceModel

set_option maxRecDepth 10000

namespace P05SafeSubspace

theorem two_dims_have_even_intersection :
    ∀ a b : Fin 8, a ≠ 0 → b ≠ 0 → a ≠ b →
    safe a.val = true → safe b.val = true → safe (a.val ^^^ b.val) = true →
    even3 a.val = true ∧ even3 b.val = true ∧ even3 (a.val ^^^ b.val) = true := by
  decide

theorem exact_canonical_checks :
    ∀ v : Fin 64, dualCheck v.val = true →
      dualCanon v.val = 21 ∨ dualCanon v.val = 22 ∨
      dualCanon v.val = 25 ∨ dualCanon v.val = 26 := by
  decide

theorem all_checks_realizable :
    dualCheck 21 = true ∧ dualCheck 22 = true ∧
    dualCheck 25 = true ∧ dualCheck 26 = true := by
  decide

end P05SafeSubspace

open P05SafeSubspace

theorem solution : P05SafeSubspace.Statement :=
  ⟨two_dims_have_even_intersection, exact_canonical_checks, all_checks_realizable⟩
