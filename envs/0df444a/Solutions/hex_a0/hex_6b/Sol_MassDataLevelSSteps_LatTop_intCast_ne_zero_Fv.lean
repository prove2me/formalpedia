-- Prove2me | solution 1 for MassDataLevelSSteps.LatTop.intCast_ne_zero_Fv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:18:17.570478+00:00
-- url     : https://prove2.me/submissions/e5523166-c217-41cd-8864-000b2cb2906c

import Mathlib
import Definitions.hex_69.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatTop
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps MassDataLevelSSteps.LatTop
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets Matrix MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
namespace MassDataLevelSSteps.LatTop
theorem _root_.solution {N : ℤ} (hN : N ≠ 0) : (N : Fv F v) ≠ 0 := by
  rw [← map_intCast (algebraMap F (Fv F v)) N]
  exact (map_ne_zero (algebraMap F (Fv F v))).mpr (Int.cast_ne_zero.mpr hN)
end MassDataLevelSSteps.LatTop
