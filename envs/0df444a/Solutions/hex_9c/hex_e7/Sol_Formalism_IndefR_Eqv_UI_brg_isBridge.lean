-- Prove2me | solution 1 for Formalism.IndefR.Eqv.UI.brg_isBridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:51:34.4457+00:00
-- url     : https://prove2.me/submissions/19a7a6e3-a042-41b6-bd87-3da99712235b

import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_dc.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InstExists
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
import Theorems.hex_74.hex_fa.Thm_Formalism_L2_SG_Closed_adelic_isomorphism_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open scoped Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.UI
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (V : HSp D)
variable {D V}
namespace Formalism.IndefR.Eqv.UI
theorem _root_.solution (fr : Frames D V) : Formalism.L2.SG.AdBridge.IsBridge (instV fr) (brg fr) := by
  exact (Formalism.L2.SG.Closed.adelic_isomorphism_statement (instV fr)).1.choose_spec
end Formalism.IndefR.Eqv.UI
