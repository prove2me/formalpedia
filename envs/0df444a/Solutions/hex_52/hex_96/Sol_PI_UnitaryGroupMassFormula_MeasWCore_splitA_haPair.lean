-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.MeasWCore.splitA_haPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:59:51.652799+00:00
-- url     : https://prove2.me/submissions/3a688c3b-a5df-4ac9-845e-bf6b5c916996

import Mathlib
import Definitions.hex_9e.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousTensMap
import Definitions.hex_93.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContSplit
import Definitions.hex_70.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousHAIff
import Theorems.hex_6d.hex_92.Thm_PI_UnitaryGroupMassFormula_MeasWCore_haMap_fst_haPair
import Theorems.hex_6c.hex_5d.Thm_PI_UnitaryGroupMassFormula_MeasWCore_haMap_snd_haPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.MeasWCore
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures NumberField MeasureTheory Topology
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {n : ℕ}
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
namespace PI.UnitaryGroupMassFormula.MeasWCore
theorem _root_.solution (g₁ : HA (Ainf F) σ J) (g₂ : HA (Af F) σ J) :
    splitA σ J (haPair σ J g₁ g₂) = (g₁, g₂) :=
  Prod.ext (haMap_fst_haPair σ J g₁ g₂) (haMap_snd_haPair σ J g₁ g₂)
end PI.UnitaryGroupMassFormula.MeasWCore
