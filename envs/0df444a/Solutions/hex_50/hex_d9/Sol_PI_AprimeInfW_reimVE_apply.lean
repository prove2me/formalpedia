-- Prove2me | solution 1 for PI.AprimeInfW.reimVE_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:04:42.533905+00:00
-- url     : https://prove2.me/submissions/6eaddeea-db50-4ea1-b82c-40c306a7bff8

import Mathlib
import Definitions.hex_5f.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NuBridgeA
import Definitions.hex_be.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NuBridge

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
open scoped TensorProduct RealInnerProductSpace FourierTransform ComplexConjugate
open MeasureTheory NumberField Topology Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets
  Formalism.L2.SG.Sub Matrix
variable {V : Type} [Fintype V] {n m : ℕ}
namespace PI.AprimeInfW
theorem _root_.solution (M : V → Matrix (Fin n) (Fin m) ℂ) : reimVE M = reimV M := rfl
end PI.AprimeInfW
