-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MeasInfW.span_univ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:05:27.564076+00:00
-- url     : https://prove2.me/submissions/f01feb89-956c-48a9-bc17-ea3ec4d757aa

import Mathlib
import Definitions.hex_95.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ConjSubMulVec
import Definitions.hex_b9.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_NilpotentMeasureRecursion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge Formalism.L2.SG.HidaSetting
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I)
namespace Formalism.L2.SG.Pf.MeasInfW
theorem _root_.solution (m : ℕ) : (Set.univ : Set (Fin m)) = {c : Fin m | c.1 < m} :=
  Set.ext fun c => ⟨fun _ => c.2, fun _ => Set.mem_univ _⟩
end Formalism.L2.SG.Pf.MeasInfW
