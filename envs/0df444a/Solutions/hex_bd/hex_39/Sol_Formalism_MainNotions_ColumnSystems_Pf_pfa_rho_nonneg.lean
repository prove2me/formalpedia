-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pfa_rho_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:35:03.876263+00:00
-- url     : https://prove2.me/submissions/45e10e61-4777-4de3-b14a-8d34269ac4c3

import Definitions.hex_7d.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Bracket
import Definitions.hex_35.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairFacts
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
import Definitions.hex_f1.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfSLine
import Definitions.hex_ae.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeOfStd
import Theorems.hex_0c.hex_b8.Thm_Formalism_MainNotions_ColumnSystems_Pf_pfa_rho_eq
import Theorems.hex_5c.hex_c4.Thm_Formalism_MainNotions_ColumnSystems_Pf_pfa_odd_nonneg
import Theorems.hex_7a.hex_9c.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_vstep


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
theorem _root_.solution [NeZero r] (hP : IsPair A Ai Ci mu lam) (hr : 2 * s + 1 ≤ r) (i : Fin s) :
    0 ≤ pairRho mu i.val := by
  rw [pfa_rho_eq]
  have hr0 : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have h1 := (wb_vstep hP (2 * i.val + 1) (by omega) (Or.inr (by omega))).1 0 hr0
  have h2 := pfa_odd_nonneg hP hr i.val (by omega)
  linarith
end Formalism.MainNotions.ColumnSystems.Pf
