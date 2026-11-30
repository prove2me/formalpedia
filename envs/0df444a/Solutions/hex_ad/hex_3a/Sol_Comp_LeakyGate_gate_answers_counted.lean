-- Prove2me | solution 1 for Comp.LeakyGate.gate_answers_counted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:36:47.862527+00:00
-- url     : https://prove2.me/submissions/8012de76-ba0e-4a10-8c87-10cb404e2817

import Definitions.hex_d9.hex_25.Def_Comp_ModelDataQualitative
import Definitions.hex_08.hex_81.Def_Comp_LeakyGateQ
import Theorems.hex_c2.hex_69.Thm_Comp_LeakyGate_gate_nonzero
import Theorems.hex_7c.hex_3f.Thm_Comp_ModelData_answers_sureSafe_of_data


set_option autoImplicit true
set_option linter.hashCommand false
open Comp
open Comp.LeakyGate
namespace Comp.LeakyGate
theorem _root_.solution :
    gate.toCsgQ.Answers gate_wf (Objective.sureSafe gateSafe) (Answer.region gateGood) :=
  gate.answers_sureSafe_of_data gate_shape gate_stochastic gate_nonzero gateSafe gateGood 2
    (by decide) (by decide)
end Comp.LeakyGate
