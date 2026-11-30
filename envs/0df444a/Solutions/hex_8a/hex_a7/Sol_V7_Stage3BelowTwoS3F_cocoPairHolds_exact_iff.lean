-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.cocoPairHolds_exact_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:35:37.107057+00:00
-- url     : https://prove2.me/submissions/f7ad605d-a64b-46bb-8b55-74f5a89d8faf

import Definitions.hex_64.hex_1c.Def_V7_Proofs_Stage3BelowTwoS3F_Normalization
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge

set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (p M : ℝ) (oracle : PairOracle d)
    (x y : Point d) :
    cocoPairHolds p M (oracle.observe x) (oracle.observe y) ↔
      CocoercivityGuard p M oracle x y := by
  rfl
end V7.Stage3BelowTwoS3F
