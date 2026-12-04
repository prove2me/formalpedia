-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.SqG.splitPair_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:37:22.858974+00:00
-- url     : https://prove2.me/submissions/e6509e6e-84ec-403f-939d-fffd956ac0c1

import Definitions.hex_75.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_EqPOfPair
import Definitions.hex_fb.hex_c2.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitPairGen
import Definitions.hex_80.hex_45.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitPairOfGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.SqG
namespace Formalism.L2.PairingIndexBounds.Eq.SqG
theorem _root_.solution (h : SplitPairGen) (D : Formalism.BasicNotions.D7) : SquareSplitPairs.SplitPair D := by
  letI := D.host.cmStar
  intro N' L' L'' hN h1 h2 n hn
  exact h D.host.E D.sp.cm.cmUnram N' L' L'' hN h1 h2 n hn
end Formalism.L2.PairingIndexBounds.Eq.SqG
