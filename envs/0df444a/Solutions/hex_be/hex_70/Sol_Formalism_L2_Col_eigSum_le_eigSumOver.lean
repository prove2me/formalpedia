-- Prove2me | solution 1 for Formalism.L2.Col.eigSum_le_eigSumOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:40:31.622535+00:00
-- url     : https://prove2.me/submissions/91da3965-6bf0-471c-897a-8aabeb6079ee

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_ad.hex_91.Thm_Formalism_L2_Col_mem_eigSumOver
import Theorems.hex_cc.hex_69.Thm_Formalism_L2_Col_tmul_mem_eigAt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open TensorProduct
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable (L : Type) [Field L] [Algebra K L]
variable {L} {op : I → End K V}
namespace Formalism.L2.Col
theorem _root_.solution (C : (I → L) → Prop) :
    eigSum op (fun x => C fun i => algebraMap K L (x i)) ≤ eigSumOver L op C :=
  iSup₂_le fun _ hx _ hv => mem_eigSumOver.2 (eigAt_le_eigSum hx (tmul_mem_eigAt hv))
end Formalism.L2.Col
