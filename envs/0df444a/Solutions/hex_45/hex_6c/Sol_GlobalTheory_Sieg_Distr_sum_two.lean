-- Prove2me | solution 1 for GlobalTheory.Sieg.Distr.sum_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:46:11.761296+00:00
-- url     : https://prove2.me/submissions/9c0c84a2-df21-4560-8d65-8bb10a030cac

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdSmoothedThetaQProductDistribution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
noncomputable section
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Distr
open Filter Topology Finset
namespace GlobalTheory.Sieg.Distr
theorem _root_.solution (m : ℕ) : 6 * ∑ j ∈ range m, (j : ℤ) ^ 2 = m * (m - 1) * (2 * m - 1) := by
  induction m with
  | zero => simp
  | succ k ih => rw [sum_range_succ]; push_cast; linear_combination ih
end GlobalTheory.Sieg.Distr
