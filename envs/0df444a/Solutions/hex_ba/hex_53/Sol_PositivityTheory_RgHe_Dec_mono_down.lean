-- Prove2me | solution 1 for PositivityTheory.RgHe.Dec.mono_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:26:05.389681+00:00
-- url     : https://prove2.me/submissions/307a58e0-300a-4454-8e61-37f678723a3c

import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
import Definitions.hex_88.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_OccurrenceOfWalk
import Theorems.hex_fa.hex_fb.Thm_PositivityTheory_RgHe_Dec_inj_merge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
variable {n : ℕ}
variable {lam : Fin (n + 1) → ℝ} {mu : Fin n → ℝ} (hl : Formalism.QuantumDeterminants.IsHCParam lam) (hm : Formalism.QuantumDeterminants.IsHCParam mu)
  {b : Fin (n + 1) ⊕ Fin n → ℕ} (hb : Mono lam mu b) {x : Fin (n + 1) ⊕ Fin n} (hx : 0 < b x)
  (hmin : ∀ y, 0 < b y → Sum.elim lam mu x ≤ Sum.elim lam mu y)
include hl hm hb hx hmin
namespace PositivityTheory.RgHe.Dec
theorem _root_.solution : Mono lam mu (Function.update b x (b x - 1)) := by
  intro y z hyz
  by_cases hy : y = x <;> by_cases hz : z = x
  · rw [hy, hz]
  · rw [hy, Function.update_self, Function.update_of_ne hz]
    have h := hb y z hyz
    rw [hy] at h
    omega
  · rw [hz, Function.update_of_ne hy, Function.update_self]
    rcases Nat.eq_zero_or_pos (b y) with h0 | hpos
    · omega
    · exfalso
      apply hy
      apply inj_merge hl hm
      rw [hz] at hyz
      exact le_antisymm hyz (hmin y hpos)
  · rw [Function.update_of_ne hy, Function.update_of_ne hz]
    exact hb y z hyz
end PositivityTheory.RgHe.Dec
