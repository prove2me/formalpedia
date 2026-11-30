-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.filter_len_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:44:48.067917+00:00
-- url     : https://prove2.me/submissions/7d008f41-8ae1-48bc-973c-2812e9397c1c

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (hP : ∀ i i' : Fin n, i ≤ i' → P i' → P i)
    (i : Fin n) : (i : ℕ) < ((List.finRange n).filter (fun i => decide (P i))).length ↔ P i := by
  have hc : ((List.finRange n).filter (fun i => decide (P i))).length =
      (Finset.univ.filter P).card := by
    rw [Fin.univ_def]
    rfl
  rw [hc]
  constructor
  · intro hlt
    by_contra hn
    have hsub : Finset.univ.filter P ⊆ Finset.Iio i := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_Iio]
      by_contra hge
      exact hn (hP i x (not_lt.1 hge) hx.2)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro hPi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter P := by
      intro x hx
      rw [Finset.mem_Iic] at hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hP x i hx hPi⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
end Formalism.MainNotions.ColumnSystems.Pf
