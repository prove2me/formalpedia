-- Prove2me | solution 1 for GlobalTheory.SWQ.FinAnnih.mul_singleV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:52:08.470575+00:00
-- url     : https://prove2.me/submissions/9ded9fe8-d40f-4989-86de-0cecf97d17e1

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Theorems.hex_34.hex_1f.Thm_GlobalTheory_SWQ_FinAnnih_evalV_singleV_self
import Theorems.hex_e8.hex_09.Thm_GlobalTheory_SWQ_FinAnnih_evalV_singleV_ne
import Theorems.hex_81.hex_48.Thm_GlobalTheory_SWQ_FinAnnih_ext_evalV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.FinAnnih
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.SWQ.FinAnnih
theorem _root_.solution (x : Af F) (v : HeightOneSpectrum (𝓞 F)) (t : Fv F v) :
    x * singleV F v t = singleV F v (evalV F v x * t) := by
  refine ext_evalV fun w => ?_
  rw [map_mul]
  rcases eq_or_ne w v with rfl | h
  · rw [evalV_singleV_self, evalV_singleV_self]
  · rw [evalV_singleV_ne _ _ h, evalV_singleV_ne _ _ h, mul_zero]
end GlobalTheory.SWQ.FinAnnih
