-- Prove2me | solution 1 for GlobalTheory.CoefDuty.OPinModel.labFixed_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T04:58:30.234592+00:00
-- url     : https://prove2.me/submissions/6a2f8382-f327-4cd8-b404-1d861199428b

import Mathlib
import Definitions.hex_53.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OExt
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabFixedOfTypesTrue
import Theorems.hex_23.hex_12.Thm_GlobalTheory_CoefDuty_OPinModel_labFixed_withLoc
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.OPinModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.HeightCounting GlobalTheory.Mem.Col2
namespace GlobalTheory.CoefDuty.OPinModel
theorem _root_.solution {hL : GlobalTheory.Published.LocalLanglandsGL} {D : D7} {cf : CharFrame D} {nch : NChoice D} {tp : TupTied D cf nch}
    (a : NAt hL D cf nch tp) : LabFixed D ↔ LabFixed a.nt.D := by
  have e : ∀ D', D' = withLoc a.nt.L → (LabFixed D' ↔ LabFixed a.nt.D) := by
    rintro _ rfl
    exact labFixed_withLoc _
  exact e D a.nt.eq
end GlobalTheory.CoefDuty.OPinModel
