-- Prove2me | solution 1 for Formalism.IndefR.Eqv.measLevExists_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:57:31.52704+00:00
-- url     : https://prove2.me/submissions/4858c8c5-4f03-4850-b1b4-955d847feb45

import Definitions.hex_1a.hex_d4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasFr
import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasLev
import Theorems.hex_ab.hex_bb.Thm_Formalism_IndefR_Eqv_isMeasLevW_exists
import Theorems.hex_5a.hex_1e.Thm_Formalism_IndefR_Eqv_MU_isMinf_exists
import Theorems.hex_81.hex_98.Thm_Formalism_IndefR_Eqv_MU_isMinf_unique
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
local notation "ρv" v => (Equiv.symm (Formalism.L2.Host.tauPl D)) v
variable (D)
namespace Formalism.IndefR.Eqv
theorem _root_.solution : MeasLevExists D := fun V hS K hK =>
  isMeasLevW_exists (V := V) (fun _ m => Lev.IsMinf m) (fun _ _ h => h.1) (fun _ => MU.isMinf_exists _ _)
    (fun _ _ _ h h' => MU.isMinf_unique h h') hS K hK
end Formalism.IndefR.Eqv
