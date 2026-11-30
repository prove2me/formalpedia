-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_two_dot_b_3db2e14d8a93
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:46:17.387359+00:00
-- url     : https://prove2.me/submissions/495656fc-374c-4c1c-a9ec-83dd4458f7b3

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_ed.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PPullbackMulMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix Real
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.PullbackMulMem
namespace GroundTheory.Heights₂.Heights.KeyFormula.PullbackMulMem
theorem _root_.solution {g : ℕ} (c : HalfChar g) (u : Fin g → ℤ) :
    ∃ s : ℤ, (intVec u ⬝ᵥ c.b) * 2 = s :=
  ⟨∑ i, u i * ((c.ε' i : ℕ) : ℤ), by
    simp only [dotProduct, HalfChar.b, intVec, Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    ring⟩
end GroundTheory.Heights₂.Heights.KeyFormula.PullbackMulMem
