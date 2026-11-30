-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.cfg_v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:07:32.650113+00:00
-- url     : https://prove2.me/submissions/69e00a53-4de3-49ba-937e-16364e99c387

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_BridgeLemma_five_le_k
import Theorems.hex_dd.hex_5c.Thm_Formalism_MainNotions_BridgeLemma_vOne_arith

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
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ D.R.k - 1) :
    (cfgOf D τ).v i = vOne D τ i := by
  show vOne D τ (D.R.k - 1) + 4 * (D.s.Del : ℝ) * ((D.R.k : ℝ) - 1 - (i : ℝ)) = vOne D τ i
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hk := five_le_k D
  rw [vOne_arith D τ (D.R.k - 2 - j) j (by omega)]
  have hc : ((D.R.k - 2 - j : ℕ) : ℝ) = (D.R.k : ℝ) - 2 - j := by
    rw [Nat.sub_sub, Nat.cast_sub (show 2 + j ≤ D.R.k by omega)]
    push_cast <;> ring
  rw [hc]
  push_cast <;> ring
end Formalism.MainNotions.BridgeLemma
