-- Prove2me | solution 1 for Formalism.L2.SG.Pf.noCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:33:15.35287+00:00
-- url     : https://prove2.me/submissions/bb26a63a-879c-4167-88cd-5b47c54c2e60

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Theorems.hex_07.hex_8d.Thm_Formalism_L2_SG_Closed_level_subgroup_is_group
import Theorems.hex_9a.hex_74.Thm_Formalism_L2_SG_Pf_NOsub_coe
import Theorems.hex_38.hex_b2.Thm_Formalism_L2_SG_Pf_NOsub_discrete
import Theorems.hex_0d.hex_63.Thm_Formalism_L2_SG_Pf_countable_of_discrete


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : D7} (X : HidaSetting D) (u : D.what₂.Word) : NOCount X u := by
  have hK := Formalism.L2.SG.Closed.level_subgroup_is_group X
  haveI := NOsub_discrete X u hK
  have hc : Countable (NOsub X u hK) := countable_of_discrete (NOsub X u hK)
  rw [NOCount, ← NOsub_coe X u hK]
  exact Set.countable_coe_iff.1 hc
end Formalism.L2.SG.Pf
