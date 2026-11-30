-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.avgKFin_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:32:13.760663+00:00
-- url     : https://prove2.me/submissions/ee66b5a9-3776-4a48-8f16-3e8e364d7622

import Definitions.hex_c5.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_TotalDegreeBindLe
import Definitions.hex_22.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfKFin
import Theorems.hex_10.hex_4e.Thm_Formalism_IndefR_Tow_SobPf_KFin_avgKFin_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
namespace Formalism.IndefR.Tow.SobPf
theorem _root_.solution : AvgKFin := KFin.avgKFin_holds
end Formalism.IndefR.Tow.SobPf
