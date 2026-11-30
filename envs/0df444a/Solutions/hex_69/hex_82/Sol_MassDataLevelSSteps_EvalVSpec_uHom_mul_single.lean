-- Prove2me | solution 1 for MassDataLevelSSteps.EvalVSpec.uHom_mul_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:55:47.270505+00:00
-- url     : https://prove2.me/submissions/848a5a66-eed4-4203-ac51-018f0d2714f5

import Mathlib
import Definitions.hex_42.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FinProjOpen
import Definitions.hex_40.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdUniq
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open MassDataLevelSSteps.EvalVSpec
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
open Formalism.MainNotions.S (AutInst)
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace MassDataLevelSSteps.EvalVSpec
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (a b : Fv F v) :
    uHom v a * singleL v b = singleL v (a * b) := by
  show (singleL v a + (1 - singleL v 1)) * singleL v b = singleL v (a * b)
  rw [add_mul, sub_mul, one_mul, ← singleL_mul, ← singleL_mul, one_mul, sub_self, add_zero]
end MassDataLevelSSteps.EvalVSpec
