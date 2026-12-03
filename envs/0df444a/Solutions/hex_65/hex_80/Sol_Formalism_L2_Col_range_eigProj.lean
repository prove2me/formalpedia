-- Prove2me | solution 1 for Formalism.L2.Col.range_eigProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:03:05.444392+00:00
-- url     : https://prove2.me/submissions/8d66f49d-3ffd-46f8-a0c6-4081485c4ccf

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_9c.hex_56.Thm_Formalism_L2_Col_eigProj_apply_mem
import Theorems.hex_b7.hex_e6.Thm_Formalism_L2_Col_eigProj_apply_of_mem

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
    (C : (I → K) → Prop) : LinearMap.range (eigProj hc hs C) = eigSum op C := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩; exact eigProj_apply_mem hc hs C v
  · intro v hv; exact ⟨v, eigProj_apply_of_mem hc hs hv⟩
end Formalism.L2.Col
