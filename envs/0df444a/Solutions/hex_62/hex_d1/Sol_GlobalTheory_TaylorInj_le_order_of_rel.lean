-- Prove2me | solution 1 for GlobalTheory.TaylorInj.le_order_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:40:33.947674+00:00
-- url     : https://prove2.me/submissions/8634f47b-d6dc-4922-9a6d-f2e4c2f32eba

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHomStatement
import Definitions.hex_1c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesInjectiveLocalRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TaylorInj
variable {σ S : Type} [CommRing S]
namespace GlobalTheory.TaylorInj
theorem _root_.solution {e : ℕ} {F G : MvPowerSeries σ S} (h : Rel e F G) : (e : ℕ∞) ≤ F.order := by
  have : F = G + (F - G) := by ring
  rw [this]
  exact le_trans (le_min h.1 (le_trans (by exact_mod_cast Nat.le_succ e) h.2)) min_order_le_add
end GlobalTheory.TaylorInj
