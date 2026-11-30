-- Prove2me | solution 1 for Formalism.IndefR.Eqv.Act.levFn_flag_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:32:11.137412+00:00
-- url     : https://prove2.me/submissions/1ac777dc-f55a-4f22-a235-22ee3df3db50

import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_8d.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqAct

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
theorem _root_.solution : Formalism.L2.DIV.levFn β (flagL L) 1 = 1 := by
  have h1 : (1 : GL (Fin V.rank) (EAf D)) ∈ Formalism.L2.DIV.lev D.sp.cm V.gram β (flagL L) := Subgroup.one_mem _
  exact (Formalism.L2.DIV.levChar D.sp.cm V.gram β (flagL L)).map_one
end Formalism.IndefR.Eqv.Act
