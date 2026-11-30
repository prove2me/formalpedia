-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_flagHsymm_succ_succ_b7b4e5b23721
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:38:30.442687+00:00
-- url     : https://prove2.me/submissions/1c4a12aa-0494-43cf-901b-003fcc05d284

import Mathlib
import Definitions.hex_09.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosure
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_a8.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreClosureNumber

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (N n k c : ℕ) :
    flagHsymm N n (k + 1) (c + 1) =
      flagHsymm N n k (c + 1) + flagVar N n k * flagHsymm N n (k + 1) c := by
  simp only [flagHsymm]
  rw [Finset.sum_range_succ', Finset.mul_sum]
  have h1 : ∀ j ∈ Finset.range (c + 1), flagHsymm N n k (c + 1 - (j + 1)) * flagVar N n k ^ (j + 1) =
      flagVar N n k * (flagHsymm N n k (c - j) * flagVar N n k ^ j) := fun j _ => by
    rw [Nat.add_sub_add_right, pow_succ]
    ring
  rw [Finset.sum_congr rfl h1, Nat.sub_zero, pow_zero, mul_one]
  exact add_comm _ _
end GroundTheory.Heights₂.Heights.NumbersDVR
