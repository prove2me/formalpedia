-- Prove2me | solution 1 for V7.Stage8Main.initial_readyInvariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:08:02.562715+00:00
-- url     : https://prove2.me/submissions/bfaefd90-0987-4a30-8876-9dffab659929

import Definitions.hex_2c.hex_f2.Def_V7_Proofs_Stage8Main_AnchorSplice
import Definitions.hex_81.hex_3d.Def_V7_Proofs_Stage2Resume_Amortization
import Definitions.hex_2d.hex_7b.Def_V7_Proofs_Stage8Main_History



set_option autoImplicit true
open V7 V7.Stage8Main
namespace V7.Stage8Main
theorem _root_.solution (data : RuntimeData d)
    (inst : PositiveInstance data.input.p d data.input.x0) :
    ReadyInvariant data inst initialRuntimeControllerState := by
  refine ⟨.nil, ?_⟩
  intro report
  refine ⟨by simp [initialRuntimeControllerState],
    by simp [initialRuntimeControllerState, RuntimeControllerState.M,
      RuntimeControllerState.D, controllerConfig], ?_⟩
  intro i current next prior hi
  simp [initialRuntimeControllerState] at hi
end V7.Stage8Main
