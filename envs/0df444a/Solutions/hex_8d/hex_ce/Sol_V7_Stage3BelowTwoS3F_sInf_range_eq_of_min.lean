-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.sInf_range_eq_of_min
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:48:33.754646+00:00
-- url     : https://prove2.me/submissions/a14f6f27-6210-4e6b-89dd-b9cb8598abd1

import Definitions.hex_64.hex_1c.Def_V7_Proofs_Stage3BelowTwoS3F_Normalization
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge

set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (f : Point d → ℝ) (z : Point d)
    (hz : ∀ y, f z ≤ f y) : sInf (Set.range f) = f z := by
  apply le_antisymm
  · exact csInf_le ⟨f z, by rintro y ⟨x, rfl⟩; exact hz x⟩ ⟨z, rfl⟩
  · apply le_csInf (Set.range_nonempty f)
    rintro y ⟨x, rfl⟩
    exact hz x
end V7.Stage3BelowTwoS3F
