-- Prove2me | solution 2 for PI.AprimeInfW.lfPush_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:39:13.904423+00:00
-- url     : https://prove2.me/submissions/c050c458-0054-4a6f-9f72-99c56a3aa69e

import Mathlib
import Definitions.hex_5a.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushLF
import Definitions.hex_a2.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushSupp
import Theorems.hex_33.hex_7c.Thm_PI_AprimeInfW_pushSupp_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open scoped TensorProduct
open MeasureTheory NumberField Topology Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Matrix
namespace PI.AprimeInfW
theorem _root_.solution (hD : DetNZ) (hL : PushLFin) : LFPush := by
  intro D X u' ψ hT μinf νinf fibInf hP
  exact ⟨pushSupp_of hD X u' ψ hT μinf νinf fibInf hP, hL X u' ψ hT μinf νinf fibInf hP⟩
end PI.AprimeInfW
