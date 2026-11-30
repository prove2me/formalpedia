-- Prove2me | solution 1 for MassDataIdxSteps.stImAloc_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:13:14.151942+00:00
-- url     : https://prove2.me/submissions/38f07f85-26cf-4bc7-8e78-b8ee6dd7d9db

import Definitions.hex_32.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAScPOneInt
import Definitions.hex_9e.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImASubKpp
import Theorems.hex_e7.hex_b4.Thm_MassDataIdxSteps_imA_sub_kpp
import Theorems.hex_54.hex_26.Thm_MassDataIdxSteps_imA_kpp_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
namespace MassDataIdxSteps
theorem _root_.solution (p : TypX X) : StImAloc X hb p :=
  Set.Subset.antisymm (imA_kpp_sub X hb p) (imA_sub_kpp X hb p)
end MassDataIdxSteps
