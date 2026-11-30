-- Prove2me | solution 1 for LateralTheory.DivDb.RepPf.coef_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:49:38.683874+00:00
-- url     : https://prove2.me/submissions/f39325f4-0288-4c81-9285-f100d688bc13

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
theorem _root_.solution {R : Subalgebra C (Mat C N)} (hM : MUnits R p E) {a : Mat C N} (ha : a ∈ R)
    (i j : Fin n) : p i * a * p j = coef p E a i j • E i j := by
  obtain ⟨c, hc⟩ := hM.2.2.2.2.2 a ha i j
  by_cases hE : E i j = 0
  · rw [hc, hE, smul_zero, smul_zero]
  · have h : ∃ c : C, E i j ≠ 0 ∧ p i * a * p j = c • E i j := ⟨c, hE, hc⟩
    unfold coef
    rw [dif_pos h]
    exact h.choose_spec.2
end LateralTheory.DivDb.RepPf
