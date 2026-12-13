-- Prove2me | solution 1 for Arm64Ct.step_running
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:58.577232+00:00
-- url     : https://prove2.me/submissions/610a0dcd-d55c-4c6b-9bc3-5262639b61ab

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part A of the Arm64Ct proof library: steps, runs, traces, low equivalence. -/

namespace Arm64Ct.PartA

open Arm64 Arm64Ct

/-! ## 1. Steps, runs and traces -/

theorem step_running {prog : Program} {s t : State} (h : Step prog s t) :
    s.status = .Running := by
  cases h <;> assumption

/-! ## 2. Low equivalence -/

end Arm64Ct.PartA

end
end

section
section
namespace Arm64Ct.DevA

theorem step_running_dev : type_of% @Arm64Ct.PartA.step_running := @Arm64Ct.PartA.step_running

end Arm64Ct.DevA

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {prog : Program} {s t : State} (h : Step prog s t) :
    s.status = .Running := by
  apply Arm64Ct.DevA.step_running_dev <;> assumption

end
