-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.IP_gIdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:05:43.029238+00:00
-- url     : https://prove2.me/submissions/86792b3a-aaeb-40eb-8cef-b865ef1964fa

import Mathlib
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_11.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocKMem
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
import Definitions.hex_a3.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CstNatCastApply
import Definitions.hex_fd.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Single
import Definitions.hex_2f.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_IdxProd
import Theorems.hex_6f.hex_5a.Thm_PI_MassDataKppVolLemmas_IP_KppS
import Theorems.hex_c9.hex_22.Thm_PI_MassDataKppVolLemmas_IP_KfS
import Theorems.hex_fe.hex_33.Thm_PI_MassDataKppVolLemmas_Bridge_tf_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets NumberField IsDedekindDomain
  Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open Formalism.MainNotions.S (AutInst)
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (hK : X.LevelSubgroupCharacter) : gIdx X hb = (levelSubgroupOfCharacter X hK).relIndex (KsetSub X.B.I) := by
  rw [gIdx, IP_KppS X hb hK, IP_KfS X hb]
  exact Subgroup.relIndex_map_map_of_injective _ _ (Bridge_tf_injective X.B.I hb)
end PI.MassDataKppVolLemmas
