-- Prove2me | solution 1 for PI.SRW.coreStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:30:49.631219+00:00
-- url     : https://prove2.me/submissions/bba60484-003f-4f86-aaec-69804875a60c

import Mathlib
import Definitions.hex_e0.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStep
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.SRW
namespace PI.SRW
theorem _root_.solution (h1 : FrameStep) (h2 : IsoStep) (h3 : AsmStep) : CoreStep := by
  intro E _ _ _ S r T aa F0 Λ hC
  obtain ⟨f, hf⟩ := h1 E S r T aa F0 Λ hC
  obtain ⟨f', hf', hiso⟩ := h2 E S r T aa F0 Λ hC f hf
  exact h3 E S r T aa F0 Λ hC f' hf' hiso
end PI.SRW
