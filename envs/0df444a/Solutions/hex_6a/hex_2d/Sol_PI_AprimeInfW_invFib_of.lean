-- Prove2me | solution 1 for PI.AprimeInfW.invFib_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:14:32.13995+00:00
-- url     : https://prove2.me/submissions/0da01e98-429b-4d7f-8bec-04b40387dd55

import Mathlib
import Definitions.hex_07.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FibInv
import Definitions.hex_4a.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FibInvT
import Theorems.hex_20.hex_21.Thm_PI_AprimeInfW_fibEqI
import Theorems.hex_8e.hex_f7.Thm_PI_AprimeInfW_fibTrans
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
open MeasureTheory NumberField Topology Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets
  Formalism.L2.SG.Sub Matrix
theorem solution (hS : SdInvG) : InvFib := by
  intro D X u' ψ hT μinf νinf fibInf hP g
  have hfib := hP.2.2.2.2.2.2
  have h := fibEqI X ψ μinf νinf _ _ hP.2.2.2.2.1 hP.2.2.2.2.2.1
    (fibTrans X μinf νinf fibInf hfib g (hS X u' ψ hT μinf νinf fibInf hP g)) hfib
  exact congrFun h (TI X u' hT)
