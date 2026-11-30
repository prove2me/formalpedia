-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.x_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:58:14.421061+00:00
-- url     : https://prove2.me/submissions/13b8c380-c2b4-42c9-97ab-b9d81ca5dca4

import Definitions.hex_9e.hex_44.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroRestrictPoints
import Definitions.hex_f5.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_IndexRaiseFirst
import Theorems.hex_56.hex_50.Thm_Formalism_L2_FormalSeriesBounds_FunEq_index_raise_first

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.FunEq
theorem _root_.solution (i : Fin dd) (γ : Fin 2 × Fin dd →₀ ℕ) {p : Fin 3 × Fin dd →₀ ℕ} (hp : p ≤ ix i V.l γ)
    (j : Fin dd) (hj : j ≠ i) : p ((0 : Fin 3), j) = 0 := by
  have h := hp ((0 : Fin 3), j)
  rw [index_raise_first, if_neg hj] at h
  exact Nat.le_zero.mp h
end Formalism.L2.FormalSeriesBounds.FunEq
