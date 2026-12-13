-- Prove2me | solution 1 for Arm64Ct.clean_nil
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:28.987235+00:00
-- url     : https://prove2.me/submissions/6ebebeff-19b3-4540-a30a-73a24c3b125e

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part A of the Arm64Ct proof library: steps, runs, traces, low equivalence. -/

namespace Arm64Ct.PartA

open Arm64 Arm64Ct

/-! ## 1. Steps, runs and traces -/

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

/-! ## 2. Low equivalence -/

end Arm64Ct.PartA

end
end

section
section
namespace Arm64Ct.DevA

theorem clean_nil_dev : type_of% @Arm64Ct.PartA.clean_nil := @Arm64Ct.PartA.clean_nil

end Arm64Ct.DevA

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution : Clean [] := by
  apply Arm64Ct.DevA.clean_nil_dev <;> assumption

end
