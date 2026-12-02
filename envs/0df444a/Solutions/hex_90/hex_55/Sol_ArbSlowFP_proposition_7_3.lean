-- Prove2me | solution 1 for ArbSlowFP.proposition_7_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:59:04.544349+00:00
-- url     : https://prove2.me/submissions/60346e10-28a7-499c-8e48-aefbc34bd071

import Mathlib
import Definitions.hex_b8.hex_1a.Def_ArbSlowFP_rpsClockData
import Definitions.hex_53.hex_f7.Def_ArbSlowFP_IsAddData

section
open Matrix

namespace ArbSlowFP.Dev.P73

theorem tests_dec : frob (testZ 2 4)
    (rpsClockData.parent.testResidual (rpsClockData.Ak + 3) 1 (1 / 2) fun _ => 0) = 0 := by
  decide +kernel

theorem weights_dec : IsTargetRow rpsClockData.parent (rpsClockData.Ak + 3) 1 (1 / 2)
    ((fun _ : Fin 3 => (2 / 27 : ℚ)) ᵥ* rpsClockData.parent.C) := by
  unfold IsTargetRow
  decide +kernel

end ArbSlowFP.Dev.P73

namespace ArbSlowFP

theorem chk_proposition_7_3 :
    IsAddData rpsClockData.parent (rpsClockData.Ak + 3) 1 (1 / 2) (fun _ => 0) (fun _ => 2 / 27) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun j => ⟨0, by simp⟩, fun i => by norm_num, ?_, ?_⟩
  · intro h he hk hh
    have : h = 4 := by obtain ⟨r, hr⟩ := he; omega
    subst this
    exact Dev.P73.tests_dec
  · exact Dev.P73.weights_dec

end ArbSlowFP
end

theorem solution : type_of% @ArbSlowFP.chk_proposition_7_3 := @ArbSlowFP.chk_proposition_7_3
