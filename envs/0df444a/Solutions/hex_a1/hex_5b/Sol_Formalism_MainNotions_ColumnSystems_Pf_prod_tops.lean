-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.prod_tops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:42:42.798138+00:00
-- url     : https://prove2.me/submissions/ea260b81-c8da-41ae-8a01-909a9403168e

import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Theorems.hex_ab.hex_d1.Thm_Formalism_MainNotions_ColumnSystems_Pf_prod_starts
import Theorems.hex_78.hex_b2.Thm_Formalism_MainNotions_ColumnSystems_Pf_prod_pos
import Theorems.hex_f4.hex_67.Thm_Formalism_MainNotions_ColumnSystems_Pf_biUnion_odd
import Theorems.hex_f6.hex_9a.Thm_Formalism_MainNotions_ColumnSystems_Pf_oddSet_disj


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
theorem _root_.solution (TT : Finset (Fin n')) (h2 : 2 ≤ numSeg TT) (h : Fin n' → ℝ) :
    ∏ s ∈ TT, h s = ∏ j, (h (segStart TT j) * ∏ i, h (segPos TT j i)) := by
  rw [Finset.prod_mul_distrib, prod_starts, Finset.prod_congr rfl fun j _ => prod_pos TT j h,
    ← Finset.prod_biUnion (fun j _ j' _ hjj => oddSet_disj TT j j' hjj), biUnion_odd TT h2,
    Finset.prod_filter_mul_prod_filter_not]
end Formalism.MainNotions.ColumnSystems.Pf
