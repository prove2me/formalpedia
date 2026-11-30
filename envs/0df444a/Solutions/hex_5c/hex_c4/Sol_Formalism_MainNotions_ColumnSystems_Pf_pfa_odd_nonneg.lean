-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pfa_odd_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:07:52.226178+00:00
-- url     : https://prove2.me/submissions/29c8fb7d-968c-4e8a-8ebf-c3bc05f4102f

import Definitions.hex_7d.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Bracket
import Definitions.hex_35.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairFacts
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
import Definitions.hex_f1.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfSLine
import Definitions.hex_ae.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeOfStd
import Theorems.hex_e5.hex_54.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_one
import Theorems.hex_8c.hex_63.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_shape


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
variable {s r A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} {lam : Fin r → ℤ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hP : IsPair A Ai Ci mu lam) (hr : 2 * s + 1 ≤ r) (i : ℕ) (hi : i ≤ s) :
    0 ≤ wbK mu (2 * i + 1) 0 := by
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; rw [wb_one hP 0]
  · exact (wb_shape hP hr i hi).1 0 h0
end Formalism.MainNotions.ColumnSystems.Pf
