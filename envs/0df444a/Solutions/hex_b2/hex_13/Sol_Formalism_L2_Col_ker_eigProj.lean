-- Prove2me | solution 1 for Formalism.L2.Col.ker_eigProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:40:44.26053+00:00
-- url     : https://prove2.me/submissions/dec5fb14-4254-4b0c-b5f7-99110eac515b

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_80.hex_aa.Thm_Formalism_L2_Col_eigProj_apply_of_mem_not
import Theorems.hex_53.hex_93.Thm_Formalism_L2_Col_sub_eigProj_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable {op : I → End K V}
namespace Formalism.L2.Col
theorem _root_.solution [FiniteDimensional K V] (hc : PairComm op) (hs : SplitOver op)
    (C : (I → K) → Prop) : LinearMap.ker (eigProj hc hs C) = eigSum op fun x => ¬ C x := by
  apply le_antisymm
  · intro v hv
    have := sub_eigProj_mem hc hs C v
    rwa [LinearMap.mem_ker.1 hv, sub_zero] at this
  · intro v hv; exact eigProj_apply_of_mem_not hc hs hv
end Formalism.L2.Col
