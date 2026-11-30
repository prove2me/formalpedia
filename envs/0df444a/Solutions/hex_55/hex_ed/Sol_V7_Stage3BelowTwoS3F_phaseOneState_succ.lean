-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.phaseOneState_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:08:14.508745+00:00
-- url     : https://prove2.me/submissions/1e2f772b-2649-4777-b29f-1a9e84c1805d

import Definitions.hex_19.hex_a4.Def_V7_Proofs_Stage3BelowTwoS3F_Shapes
import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
import Theorems.hex_08.hex_d2.Thm_V7_Stage3BelowTwoS3F_normalizedGradient_phaseOne
import Theorems.hex_1a.hex_e9.Thm_V7_Stage3BelowTwoS3F_primalState_succ


set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
attribute [local instance] V7.Stage3BelowTwoS3F.semanticsPropDecidable
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (k : ℕ) :
    phaseOneState p eps M D x0 oracle (k + 1) =
      let state := phaseOneState p eps M D x0 oracle k
      let sNext := state.s - increment (horizon p eps M D) k •
        normalizedGradient M D (phaseOneObs p eps M D x0 oracle k)
      let vNext := belowMirrorMap p sNext
      let xNext :=
        (weight (horizon p eps M D) k /
          weight (horizon p eps M D) (k + 1)) • state.x +
        (increment (horizon p eps M D) (k + 1) /
          weight (horizon p eps M D) (k + 1)) • vNext +
        (increment (horizon p eps M D) k /
          weight (horizon p eps M D) (k + 1)) • (vNext - state.v)
      ⟨sNext, vNext, xNext⟩ := by
  unfold phaseOneState
  rw [primalState_succ]
  rw [normalizedGradient_phaseOne]
  rfl
end V7.Stage3BelowTwoS3F
