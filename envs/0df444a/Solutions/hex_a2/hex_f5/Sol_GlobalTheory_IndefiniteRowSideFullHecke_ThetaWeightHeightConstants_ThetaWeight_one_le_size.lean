-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants.ThetaWeight.one_le_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:44:50.549337+00:00
-- url     : https://prove2.me/submissions/9fe14834-5621-484c-ae15-34d60392c33b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_bd.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaWeightHeightConstants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants
open Formalism.BasicNotions NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants.ThetaWeight
variable {D : D7} {j : Lift D.R}
namespace GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants.ThetaWeight
theorem _root_.solution {G : ThetaWeight D j} (h : G.Dominant) : 1 ≤ G.size := by
  have : 0 ≤ G.DF := Finset.sum_nonneg fun τ _ =>
    add_nonneg (Finset.sum_nonneg fun i _ => (h τ).1 i) (Finset.sum_nonneg fun i _ => (h τ).2 i)
  unfold size; omega
end GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants.ThetaWeight
