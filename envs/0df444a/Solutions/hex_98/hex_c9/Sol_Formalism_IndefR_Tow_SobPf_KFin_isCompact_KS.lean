-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.KFin.isCompact_KS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:17:06.086803+00:00
-- url     : https://prove2.me/submissions/ccdaa526-46d8-43b7-b3d4-9c070405e136

import Definitions.hex_a5.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfHaar
import Definitions.hex_c5.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_TotalDegreeBindLe
import Theorems.hex_f8.hex_78.Thm_Formalism_IndefR_Tow_SobPf_isCompact_KAt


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
open Formalism.IndefR.Tow.SobPf.KFin
variable {n : ℕ}
namespace Formalism.IndefR.Tow.SobPf.KFin
theorem _root_.solution {G s : Matrix (Fin n) (Fin n) ℂ} (hs : IsCartanInv G s) : IsCompact (KS G s) := isCompact_KAt hs
end Formalism.IndefR.Tow.SobPf.KFin
