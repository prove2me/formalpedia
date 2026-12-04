-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocF.locFactor_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:48:50.349943+00:00
-- url     : https://prove2.me/submissions/96689ec7-d5d4-4ea8-87b8-ed9aa43fa6dc

import Mathlib
import Definitions.hex_92.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocScalarPf
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniqGen
import Definitions.hex_fb.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuBesselLoc
import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4f.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorPf
import Theorems.hex_bc.hex_21.Thm_Formalism_L2_SG_Pf_LocF_locFactor_of_clauses

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open scoped InnerProductSpace ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocF
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
namespace Formalism.L2.SG.Pf.LocF
theorem _root_.solution (hCA : ContAll) (hEA : EquivAll) (hRA : ReprodAll) (hLA : L2ConditionAllChoices)
    (hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D) (C : Choice X θ) : LocFactor C :=
  locFactor_of_clauses C (hCA D X θ C) (hEA D X θ C) (hRA D hG X θ C) (hLA D hG X θ C)
end Formalism.L2.SG.Pf.LocF
