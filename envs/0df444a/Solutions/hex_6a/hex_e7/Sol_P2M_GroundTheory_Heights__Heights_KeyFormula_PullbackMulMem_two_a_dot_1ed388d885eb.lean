-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_two_a_dot_1ed388d885eb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:46:15.122701+00:00
-- url     : https://prove2.me/submissions/18394adf-d210-4442-916d-a52ea618265a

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
theorem _root_.solution {g : ℕ} (c : HalfChar g) (v : Fin g → ℤ) :
    ∃ s : ℤ, (c.a ⬝ᵥ intVec v) * 2 = s :=
  ⟨∑ i, ((c.ε i : ℕ) : ℤ) * v i, by
    simp only [dotProduct, HalfChar.a, intVec, Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    ring⟩
end GroundTheory.Heights₂.Heights.KeyFormula.PullbackMulMem
