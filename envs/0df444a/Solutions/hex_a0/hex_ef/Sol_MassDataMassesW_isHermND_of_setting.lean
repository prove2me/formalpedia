-- Prove2me | solution 1 for MassDataMassesW.isHermND_of_setting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:19:31.636638+00:00
-- url     : https://prove2.me/submissions/c2ff007f-ae35-429e-be4e-4565e2b9ab03

import Mathlib
import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_91.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExFDStabFin
import Definitions.hex_68.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsHermNDOfSetting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets
open scoped TensorProduct
open MassDataMassesW
namespace MassDataMassesW
theorem _root_.solution {D : D7} (X : HidaSetting D) : IsHermND X.B.I.cm.sig X.B.I.J :=
  ⟨fun i j => congrFun (congrFun X.B.I.J_herm i) j, X.B.I.J_det⟩
end MassDataMassesW
