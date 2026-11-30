-- Prove2me | solution 1 for MassDataMassesW.KCptW.continuous_crdAll_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:11:47.520793+00:00
-- url     : https://prove2.me/submissions/c484eb45-c4af-4841-8e01-4342b51c0a86

import Definitions.hex_86.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_AlgebraMapMemOv
import Definitions.hex_f7.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ContinuousCrdAllSymm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.KCptW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation MassDataLevelSSteps.LatTop MassDataLevelSSteps Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] {n : ℕ}
namespace MassDataMassesW.KCptW
theorem _root_.solution : Continuous (crdAll (F := F) (E := E) (n := n)).symm := by
  have : IsModuleTopology (Af F) (Af F ⊗[F] E) := ⟨rfl⟩
  have h := IsModuleTopology.continuous_of_linearMap (R := Af F)
    (crdAll (F := F) (E := E) (n := n)).symm.toLinearMap
  exact h
end MassDataMassesW.KCptW
