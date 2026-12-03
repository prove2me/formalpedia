-- Prove2me | solution 1 for Formalism.L2.Col.eq_of_occurs_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:02:36.996644+00:00
-- url     : https://prove2.me/submissions/669b2c7b-8cd1-454a-ab70-f82d36fe748f

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_7e.hex_a0.Thm_Formalism_L2_Col_eigAt_le
import Theorems.hex_e3.hex_df.Thm_Formalism_L2_NCov_eq_of_le_maxGen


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
theorem _root_.solution {x : I → K} (hx : Occurs op x) {i : I} {a : K}
    (h : eigAt op x ≤ (op i).maxGenEigenspace a) : x i = a :=
  eq_of_le_maxGen hx (eigAt_le op x i) h
end Formalism.L2.Col
