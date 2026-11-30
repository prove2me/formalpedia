-- Prove2me | solution 1 for Formalism.IndefR.Eqv.gQ_countable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:18:29.380996+00:00
-- url     : https://prove2.me/submissions/f18059f5-1e18-4984-9fde-274af5351d69

import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Definitions.hex_db.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_HfinExistsMat
import Definitions.hex_c6.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FdomExistsAll
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Theorems.hex_bf.hex_3a.Thm_Formalism_IndefR_Eqv_G5_hfin_countable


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
theorem _root_.solution (V : HSp D) : Countable (GQ V) := G5.hfin_countable D.sp.cm.sig V.gram
end Formalism.IndefR.Eqv
