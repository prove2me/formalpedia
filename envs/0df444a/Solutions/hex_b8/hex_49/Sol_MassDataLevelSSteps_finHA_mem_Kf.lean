-- Prove2me | solution 1 for MassDataLevelSSteps.finHA_mem_Kf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:13:42.294214+00:00
-- url     : https://prove2.me/submissions/2c19be41-7afc-45c5-8665-21379e042d58

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_67.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ConjugateLevelLeMaximalCompact
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_aa.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_K2uLeKfHolds
import Theorems.hex_df.hex_10.Thm_PI_MassDataKppVolLemmas_Bridge_mem_Kf_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
namespace MassDataLevelSSteps
theorem _root_.solution {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (x : X.B.I.Gf)
    (hx : x ∈ X.B.I.Kset) :
    finHA X hb x ∈ Kf X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) :=
  (PI.MassDataKppVolLemmas.Bridge_mem_Kf_iff X.B.I hb x).2 hx
end MassDataLevelSSteps
