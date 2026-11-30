-- Prove2me | solution 1 for P2M_Formalism_IndefR_Eqv_measurableMul__GA_eadd0eceb1ac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:41:01.04072+00:00
-- url     : https://prove2.me/submissions/b2b820c1-2193-4843-a2a2-4227bf6c705f

import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Definitions.hex_db.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_HfinExistsMat
import Definitions.hex_c6.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FdomExistsAll
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Theorems.hex_e6.hex_25.Thm_Formalism_IndefR_Eqv_ga_facts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.IndefR.Eqv
theorem _root_.solution (V : HSp D) : MeasurableMul₂ (GA D V) := by
  obtain ⟨h1, -, -, h4, h5⟩ := ga_facts D V
  infer_instance
end Formalism.IndefR.Eqv
