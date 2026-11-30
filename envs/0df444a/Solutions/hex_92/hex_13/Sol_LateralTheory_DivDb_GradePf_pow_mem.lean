-- Prove2me | solution 1 for LateralTheory.DivDb.GradePf.pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:51:08.458146+00:00
-- url     : https://prove2.me/submissions/93b2b4dc-0635-4cb0-9a72-601686e3b8dd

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
theorem _root_.solution (f : Module.End C (Mat C N)) (g : Submodule C (Mat C N))
    (hf : ∀ Y ∈ g, f Y ∈ g) (k : ℕ) : ∀ Y ∈ g, (f ^ k) Y ∈ g := by
  induction k with
  | zero => intro Y hY; simpa using hY
  | succ k ih => intro Y hY; rw [pow_succ', Module.End.mul_apply]; exact hf _ (ih Y hY)
end LateralTheory.DivDb.GradePf
