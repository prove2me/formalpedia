-- Prove2me | solution 1 for Formalism.IndefR.Eqv.finE_brg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:35:53.594566+00:00
-- url     : https://prove2.me/submissions/ad570c0c-5f37-4500-b101-e6df4fad33b3

import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_af.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasBrg
import Theorems.hex_85.hex_22.Thm_Formalism_IndefR_Eqv_tauF_eq
import Theorems.hex_9c.hex_e7.Thm_Formalism_IndefR_Eqv_UI_brg_isBridge
import Theorems.hex_9b.hex_8e.Thm_PI_InvTopW_tauF_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (fr : UI.Frames D V)
namespace Formalism.IndefR.Eqv
theorem _root_.solution (x : (UI.instV fr).GA) : Lev.finE V (UI.brg fr x) = (x.2.1 : GL (Fin V.rank) (Lev.EAf D)) := by
  apply Units.ext
  have hb := ((UI.brg_isBridge fr) x).2
  unfold Formalism.L2.SG.AdBridge.ofHAFin at hb
  rw [tauF_eq] at hb
  exact hb.symm
end Formalism.IndefR.Eqv
