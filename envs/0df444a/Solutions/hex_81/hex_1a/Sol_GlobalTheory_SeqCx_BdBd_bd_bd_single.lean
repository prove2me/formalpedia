-- Prove2me | solution 1 for GlobalTheory.SeqCx.BdBd.bd_bd_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:14:12.936548+00:00
-- url     : https://prove2.me/submissions/04bb8d4d-5608-4fa6-a930-43f1db8f485b

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_13.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainBoundaryCompBoundaryApply
import Theorems.hex_3e.hex_0f.Thm_GlobalTheory_SeqCx_BdBd_bd_single
import Theorems.hex_20.hex_57.Thm_GlobalTheory_SeqCx_BdBd_bd_single_cons
import Theorems.hex_2a.hex_c4.Thm_GlobalTheory_SeqCx_BdBd_bd_consMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.BdBd
namespace GlobalTheory.SeqCx.BdBd
theorem _root_.solution (V : Type) (l : List V) : bd V (bd V (Finsupp.single l 1)) = 0 := by
  induction l with
  | nil => simp [bd_single]
  | cons x l ih =>
    rw [bd_single_cons, map_sub]
    have := congrArg (fun f => f (bd V (Finsupp.single l 1))) (bd_consMap V x)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at this
    rw [this, ih, map_zero]
    abel
end GlobalTheory.SeqCx.BdBd
