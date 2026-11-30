-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.cast_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:37:53.875427+00:00
-- url     : https://prove2.me/submissions/e404b479-400e-49ff-a626-729f1e7a302d

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (m : ℕ) (hm : 1 ≤ m) : ((m * (m - 1) / 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  have h2 : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
  have h3 : ((m * (m - 1) / 2 : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) / ((2 : ℕ) : ℝ) :=
    Nat.cast_div h2 (by norm_num)
  rw [h3, Nat.cast_mul, Nat.cast_sub hm]
  norm_num
end Formalism.MainNotions.BridgeLemma
