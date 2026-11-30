-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.normalizedGradient_phaseTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:56:14.040845+00:00
-- url     : https://prove2.me/submissions/d66dc70f-587e-49e7-b83b-405171fc8e2b

import Definitions.hex_19.hex_a4.Def_V7_Proofs_Stage3BelowTwoS3F_Shapes
import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics

set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
attribute [local instance] V7.Stage3BelowTwoS3F.semanticsPropDecidable
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (k : ℕ) :
    normalizedGradient M D (phaseTwoObs p eps M D x0 oracle k) =
      (phaseTwoOracle p eps M D x0 oracle).gradient
        (dualQ p (horizon p eps M D)
          (phaseTwoOracle p eps M D x0 oracle) k) := by
  rfl
end V7.Stage3BelowTwoS3F
