-- Prove2me | solution 1 for GlobalTheory.Mem.Top.V4.muIsW_of_muIs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:32:11.939809+00:00
-- url     : https://prove2.me/submissions/554570cb-afe4-4714-84d7-048ba9de4a52

import Mathlib
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmbientBaseHeq
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_39.hex_94.Thm_P2M_Formalism_DivisionValues_ReductionFirst_InS_star__e6df83696a45


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.V4
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
namespace GlobalTheory.Mem.Top.V4
theorem _root_.solution {X : Stages} {f : Fr X.B.toPre} {T : TwDat X.B} {xi : X.C.Tup → HChar X.B.host.E} (h : MuIs X f T xi) :
    MuIsW X f T {w | X.B.places.resChar w ∈ T.pl} xi :=
  ⟨h.inj, h.range, h.mu0, h.star, h.star', h.tw, h.on, h.off, fun _ hw => hw, fun w hw => (T.off w hw).1⟩
end GlobalTheory.Mem.Top.V4
