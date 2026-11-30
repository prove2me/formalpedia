-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_isPairExpansion_zero_zero_769e34682eac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:41:59.541889+00:00
-- url     : https://prove2.me/submissions/6be4954a-7ea8-4221-b37b-8ffd9bce82d6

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
theorem _root_.solution {n m : ℕ} : IsPairExpansion m (0 : MvPolynomial (Fin n) ℤ) 0 :=
  ⟨by simp, fun _ => isHomogeneous_zero _ _ _⟩
end GroundTheory.Heights₂.Heights.NumbersDVR
