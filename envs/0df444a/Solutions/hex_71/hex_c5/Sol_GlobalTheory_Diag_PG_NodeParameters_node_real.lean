-- Prove2me | solution 1 for GlobalTheory.Diag.PG.NodeParameters.node_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:36:33.615847+00:00
-- url     : https://prove2.me/submissions/68161e77-3fce-4d72-a57d-73be7f5e9358

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NodesOfSizeData
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Diag.PG
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.NodeParameters
namespace GlobalTheory.Diag.PG.NodeParameters
theorem _root_.solution {bj ej w eta t x s : ℝ} (hw : w ≤ ej) (hc : -eta ≤ bj - ej) (ht : 1 ≤ t) (he : 0 < eta)
    (hte : t * eta ≤ w / x) (hx2 : 2 ≤ x) (hw0 : 0 < w) (hs : s ≤ w / 2) : s ≤ bj := by
  have h1 : eta ≤ t * eta := le_mul_of_one_le_left he.le ht
  have h2 : w / x ≤ w / 2 := div_le_div_of_nonneg_left hw0.le two_pos hx2
  linarith only [hw, hc, h1, h2, hte, hs]
end GlobalTheory.Diag.PG.NodeParameters
