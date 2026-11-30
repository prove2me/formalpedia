-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods.eisSum_eq_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:48:41.673703+00:00
-- url     : https://prove2.me/submissions/ea3af88f-99be-4984-818d-310b7f18e5f3

import Mathlib
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods
namespace GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods
theorem _root_.solution (L : PeriodPair) {k : ℕ} (hk : k ≠ 0) :
    eisSum L.lattice.toAddSubgroup k = L.G k := by
  let i : {ω : ℂ // ω ∈ L.lattice.toAddSubgroup ∧ ω ≠ 0} → L.lattice := fun ω => ⟨ω.1, ω.2.1⟩
  have hi : Function.Injective i := fun a b h => Subtype.ext (congrArg (fun x : L.lattice => (x : ℂ)) h)
  refine hi.tsum_eq (f := fun l : L.lattice => ((l : ℂ) ^ k)⁻¹) ?_
  intro l hl
  refine ⟨⟨l, l.2, fun h0 => hl ?_⟩, rfl⟩
  simp [h0, hk]
end GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods
