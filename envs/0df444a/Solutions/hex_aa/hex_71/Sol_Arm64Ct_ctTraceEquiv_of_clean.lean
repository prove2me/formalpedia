-- Prove2me | solution 1 for Arm64Ct.ctTraceEquiv_of_clean
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:42:54.311617+00:00
-- url     : https://prove2.me/submissions/9f1b518b-e3c6-402d-8d62-31dde98cba10

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part A of the Arm64Ct proof library: steps, runs, traces, low equivalence. -/

namespace Arm64Ct.PartA

open Arm64 Arm64Ct

/-! ## 1. Steps, runs and traces -/

theorem ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  refine ⟨tr, ?_, ?_⟩ <;>
  · unfold ctTrace?
    induction tr with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, h a (by simp), ih (fun e he => h e (by simp [he]))]
      rfl

/-! ## 2. Low equivalence -/

end Arm64Ct.PartA

end
end

section
section
namespace Arm64Ct.DevA

theorem ctTraceEquiv_of_clean_dev : type_of% @Arm64Ct.PartA.ctTraceEquiv_of_clean := @Arm64Ct.PartA.ctTraceEquiv_of_clean

end Arm64Ct.DevA

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  apply Arm64Ct.DevA.ctTraceEquiv_of_clean_dev <;> assumption

end
