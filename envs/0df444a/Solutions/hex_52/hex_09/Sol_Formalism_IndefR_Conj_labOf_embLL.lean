-- Prove2me | solution 1 for Formalism.IndefR.Conj.labOf_embLL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:39:46.588974+00:00
-- url     : https://prove2.me/submissions/030e4867-08f9-4404-9ffa-851ecfdd02c1

import Definitions.hex_b2.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_IsThPKernelSigBase
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ed.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjLemmas
import Theorems.hex_7e.hex_59.Thm_Formalism_IndefR_Conj_labUnique
import Theorems.hex_7e.hex_ce.Thm_Formalism_IndefR_Conj_labOf_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.FrobeniusOrbits
open Formalism Formalism.IndefR Formalism.IndefR.Conj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Conj
theorem _root_.solution : labOf (D := D) D.what₂.embLL = baseLab D := labOf_base labUnique
end Formalism.IndefR.Conj
