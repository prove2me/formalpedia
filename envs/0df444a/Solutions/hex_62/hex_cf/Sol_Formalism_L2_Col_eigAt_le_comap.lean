-- Prove2me | solution 1 for Formalism.L2.Col.eigAt_le_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:02:38.327245+00:00
-- url     : https://prove2.me/submissions/73e41d9a-ab04-432e-8e0f-92a44fbecc02

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_7e.hex_a0.Thm_Formalism_L2_Col_eigAt_le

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
theorem _root_.solution {g : End K V} (hg : ∀ i, Commute (op i) g) (x : I → K) :
    eigAt op x ≤ (eigAt op x).comap g := by
  intro v hv
  rw [Submodule.mem_comap, eigAt, Submodule.mem_iInf]
  intro i
  exact mapsTo_maxGenEigenspace_of_comm (hg i) (x i) (eigAt_le op x i hv)
end Formalism.L2.Col
