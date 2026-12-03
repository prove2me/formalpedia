-- Prove2me | solution 1 for Formalism.L2.Col.span_le_eigSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:03:06.593203+00:00
-- url     : https://prove2.me/submissions/ede5b3b9-c333-476a-b3c4-7f4bff9cc9cf

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_b8.hex_75.Thm_Formalism_L2_Col_mem_eigAt_of_forall_apply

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
variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V] {op : I → End K V}
namespace Formalism.L2.Col
theorem _root_.solution (b : Basis J K V) (e : J → I → K)
    (h : ∀ i j, op i (b j) = e j i • b j) (C : (I → K) → Prop) :
    Submodule.span K (b '' {j | C (e j)}) ≤ eigSum op C := by
  rw [Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  exact eigAt_le_eigSum (C := C) (x := e j) hj (mem_eigAt_of_forall_apply fun i => h i j)
end Formalism.L2.Col
