-- Prove2me | solution 1 for Arm64Ct.clean_memWrite
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:44:09.971821+00:00
-- url     : https://prove2.me/submissions/4a268ee4-54c5-4926-9259-ae166b97895b

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part A of the Arm64Ct proof library: steps, runs, traces, low equivalence. -/

namespace Arm64Ct.PartA

open Arm64 Arm64Ct

/-! ## 1. Steps, runs and traces -/

theorem clean_memWrite (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

/-! ## 2. Low equivalence -/

end Arm64Ct.PartA

end
end

section
section
namespace Arm64Ct.DevA

theorem clean_memWrite_dev : type_of% @Arm64Ct.PartA.clean_memWrite := @Arm64Ct.PartA.clean_memWrite

end Arm64Ct.DevA

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  apply Arm64Ct.DevA.clean_memWrite_dev <;> assumption

end
