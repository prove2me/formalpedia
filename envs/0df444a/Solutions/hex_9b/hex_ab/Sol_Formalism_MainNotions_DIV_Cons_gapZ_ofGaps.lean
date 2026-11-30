-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Cons.gapZ_ofGaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:06:40.909833+00:00
-- url     : https://prove2.me/submissions/142d6713-bee0-4239-b875-a722b71b2073

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
import Theorems.hex_cd.hex_6e.Thm_Formalism_MainNotions_DIV_Cons_ofGaps_succ
import Theorems.hex_d1.hex_71.Thm_Formalism_MainNotions_DIV_Cons_ofGaps_last

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Cons
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Cons
theorem _root_.solution {p : ℕ} (g : Fin p → ℕ) (i : Fin p) : WeightAlgebra.gapZ (ofGaps g) i = g i := by
  unfold WeightAlgebra.gapZ
  split_ifs with h
  · rw [ofGaps_succ g i h]
    push_cast
    ring
  · rw [ofGaps_last g i h]
end Formalism.MainNotions.DIV.Cons
