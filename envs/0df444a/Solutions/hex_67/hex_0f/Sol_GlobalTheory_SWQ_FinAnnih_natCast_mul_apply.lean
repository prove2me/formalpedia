-- Prove2me | solution 1 for GlobalTheory.SWQ.FinAnnih.natCast_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:52:10.387626+00:00
-- url     : https://prove2.me/submissions/57b23340-10f1-45a0-b961-dd1004e43345

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis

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
theorem _root_.solution (m : ℕ) (x : Af F) (v : HeightOneSpectrum (𝓞 F)) :
    evalV F v ((m : Af F) * x) = (m : Fv F v) * evalV F v x := by
  rw [map_mul, map_natCast]
end GlobalTheory.SWQ.FinAnnih
