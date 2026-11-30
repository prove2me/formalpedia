-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.geo_sum_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:31:55.242885+00:00
-- url     : https://prove2.me/submissions/e9dacebf-65d3-4a18-b077-b69daff4212c

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
variable {j : ℕ} (hj : j ≤ r + 1)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hj' : j ≤ r + 1) (g : ℕ → E) (hg : ∀ i, j ≤ i + 1 → g i = 0) :
    ∑ i ∈ Finset.range r, g i = ∑ i ∈ Finset.range j, g i := by
  rcases Nat.lt_or_ge r j with h | h
  · have hj1 : j = r + 1 := by omega
    subst hj1
    rw [Finset.sum_range_succ, hg r le_rfl, add_zero]
  · rw [← Finset.sum_range_add_sum_Ico _ h]
    rw [Finset.sum_eq_zero (s := Finset.Ico j r) (fun i hi => hg i (by rw [Finset.mem_Ico] at hi; omega)),
      add_zero]
end Formalism.MainNotions.BridgeLemma
