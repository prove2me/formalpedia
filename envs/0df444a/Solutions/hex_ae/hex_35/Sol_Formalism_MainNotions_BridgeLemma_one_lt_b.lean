-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.one_lt_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:41:36.445385+00:00
-- url     : https://prove2.me/submissions/95f51de7-2a29-46bd-859b-f6a3424013fc

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Theorems.hex_f4.hex_c2.Thm_Formalism_MainNotions_BridgeLemma_one_le_L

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
theorem _root_.solution {D : D7} (large₂ : SizeData₂ D) : 1 < large₂.sc.b := by
  have h := one_le_L large₂
  unfold Scale.b
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by linarith)
end Formalism.MainNotions.BridgeLemma
