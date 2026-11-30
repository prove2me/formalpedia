-- Prove2me | solution 1 for Formalism.IndefR.Eqv.Act.has_type_of_level_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:57:30.383337+00:00
-- url     : https://prove2.me/submissions/72e3fd26-cb7d-4678-9f32-5f3fddc91bb1

import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_8d.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqAct
import Theorems.hex_c5.hex_8d.Thm_Formalism_IndefR_Eqv_Act_hasType_rTrc
import Theorems.hex_11.hex_0b.Thm_Formalism_IndefR_Eqv_Act_level_action_eq_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.Act
open Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank}
namespace Formalism.IndefR.Eqv.Act
theorem _root_.solution (hL : LiftsExist V β L) (g0 : Formalism.L2.DIV.G0 L.Pg L.r) {F : GA D V → ℂ}
    (hF : HasType V β (flag1L L) F) : HasType V β (flag1L L) (actG0 V β L g0 F) := by
  obtain ⟨κ, hκ⟩ := hL g0
  rw [level_action_eq_lift hF hκ]
  exact hasType_rTrc hF hκ.1 hκ.2.1 _
end Formalism.IndefR.Eqv.Act
