-- Prove2me | solution 1 for LateralTheory.DivDb.RepPf.expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:49:35.499044+00:00
-- url     : https://prove2.me/submissions/c4d0eb7d-cd6e-46e7-aad8-d3c3565456db

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.RepPf
variable {C : Type} [Field C] {N n : ℕ}
variable (p : Fin n → Mat C N) (E : Fin n → Fin n → Mat C N)
variable {p E}
namespace LateralTheory.DivDb.RepPf
theorem _root_.solution (hp : Sys p) (a b : Mat C N) (i k : Fin n) :
    p i * (a * b) * p k = ∑ j, (p i * a * p j) * (p j * b * p k) := by
  have h : ∀ j, (p i * a * p j) * (p j * b * p k) = p i * a * p j * b * p k := by
    intro j
    calc (p i * a * p j) * (p j * b * p k) = p i * a * (p j * p j) * b * p k := by
          simp only [mul_assoc]
      _ = _ := by rw [(hp.1.idem j).eq]
  simp only [h]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hp.1.complete, mul_one]
  simp only [mul_assoc]
end LateralTheory.DivDb.RepPf
