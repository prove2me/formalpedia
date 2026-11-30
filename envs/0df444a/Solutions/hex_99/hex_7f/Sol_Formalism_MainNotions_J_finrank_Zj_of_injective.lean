-- Prove2me | solution 1 for Formalism.MainNotions.J.finrank_Zj_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:58:41.052967+00:00
-- url     : https://prove2.me/submissions/4d934edb-5d5c-4ab6-81da-2d09e8a7d01d

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_49.hex_e4.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {R : Ranks} (D : Rows.Data R) (μ : D.Tup) (j : ℕ)
    (h : Function.Injective (D.thetaT μ j)) :
    Module.finrank ℂ (D.Zj μ j) = Module.finrank ℂ (D.Mj j) :=
  LinearMap.finrank_range_of_inj h
end Formalism.MainNotions.J
