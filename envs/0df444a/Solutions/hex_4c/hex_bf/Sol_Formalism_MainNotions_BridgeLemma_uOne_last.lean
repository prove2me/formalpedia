-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.uOne_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:48:16.314725+00:00
-- url     : https://prove2.me/submissions/03c46500-2ada-4c37-97c9-1fa2bdc34921

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Theorems.hex_a5.hex_9d.Thm_Formalism_MainNotions_BridgeLemma_uOne_succ
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_BridgeLemma_five_le_k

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
theorem _root_.solution (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) : uOne D u τ D.R.k = uOne D D.u₀ τ D.R.k := by
  have hk := five_le_k D
  have e1 := uOne_succ D u τ (D.R.k - 1) (by omega)
  have e2 := uOne_succ D D.u₀ τ (D.R.k - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ D.R.k)] at e1 e2
  rw [e1, e2, D.hcW_last u τ (by omega), D.hcW_last D.u₀ τ (by omega)]
end Formalism.MainNotions.BridgeLemma
