-- Prove2me | solution 1 for LateralTheory.DivDb.GradePf.pow_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:51:03.236983+00:00
-- url     : https://prove2.me/submissions/de309b35-640e-466b-867b-213996c7ee14

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_8e.hex_3e.Def_Development_EtaleCohomology_DivisorCycles_GradePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.GradePf
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.GradePf
theorem _root_.solution (f : Module.End C (Mat C N)) (Z : Mat C N) (c : C) (h : f Z = c • Z) (k : ℕ) :
    (f ^ k) Z = c ^ k • Z := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]
end LateralTheory.DivDb.GradePf
