-- Prove2me | solution 1 for PI.AprimeInfW.thetaInf_inclR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:08:41.903552+00:00
-- url     : https://prove2.me/submissions/d4f45269-6446-4202-8c6b-233da8a4ee6c

import Mathlib
import Definitions.hex_49.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FixIffSpan
import Definitions.hex_b8.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_StdConjExOfWitt
import Theorems.hex_a3.hex_bf.Thm_PI_AprimeInfW_thetaInf_tmul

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
open MeasureTheory Topology Filter Metric NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal Formalism.MainNotions.S Formalism.L2.SG.AdBridge
  Formalism.L2.SG.Measures
open scoped TensorProduct Matrix
namespace PI.AprimeInfW
theorem _root_.solution {D : D7} (X : HidaSetting D) (v : InfinitePlace X.B.I.F) (e : X.B.I.E) :
    PI.AprimeInfU.thetaInf X v (inclR (Ainf X.B.I.F) e) = X.B.I.φ v e := by
  rw [show inclR (Ainf X.B.I.F) e = (1 : Ainf X.B.I.F) ⊗ₜ[X.B.I.F] e from rfl, thetaInf_tmul, map_one, one_mul]
end PI.AprimeInfW
