-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.Vand_u
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:39:10.575247+00:00
-- url     : https://prove2.me/submissions/ef276773-6e8e-41c3-b78a-7d760e09398f

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Theorems.hex_a5.hex_9d.Thm_Formalism_MainNotions_BridgeLemma_uOne_succ
import Theorems.hex_5b.hex_5b.Thm_Formalism_MainNotions_BridgeLemma_cfg_u
import Theorems.hex_6c.hex_15.Thm_Formalism_MainNotions_BridgeLemma_Vand_eq_vand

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
theorem _root_.solution (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau)
    (h5 : ¬ IsTop D τ → uOne D u τ D.R.k = vOne D τ (D.R.k - 1) - 1 / 2) :
    Sz.Vand D.R.k ((cfgOf D τ).u (deOf D u)) = vand (uS D u τ) := by
  apply Vand_eq_vand
  intro a
  rw [cfg_u D u τ h5 (a.1 + 1) (by omega) (by have := a.isLt; omega), uOne_succ D u τ a.1 a.isLt]
  rfl
end Formalism.MainNotions.BridgeLemma
