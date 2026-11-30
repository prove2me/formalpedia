-- Prove2me | solution 1 for GlobalTheory.Survey.IrrationalRotationBlocks.bk_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:36:16.820205+00:00
-- url     : https://prove2.me/submissions/217aa7c6-a594-4019-a104-62d612dd14c4

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7b.hex_b8.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_IrrationalRotationBk
import Theorems.hex_cc.hex_9d.Thm_GlobalTheory_Survey_IrrationalRotationBlocks_buRational_withBk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.IrrationalRotationBlocks
open Formalism.BasicNotions NumberField
namespace GlobalTheory.Survey.IrrationalRotationBlocks
theorem _root_.solution (D : D7) (B B') (h : (withBk D B).BuRational) (h' : (withBk D B').BuRational) : B = B' := by
  funext u
  ext φ x
  exact D.what₂.embLL.injective (((buRational_withBk D B).1 h u φ x).symm.trans ((buRational_withBk D B').1 h' u φ x))
end GlobalTheory.Survey.IrrationalRotationBlocks
