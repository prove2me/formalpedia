-- Prove2me | solution 1 for GlobalTheory.FlagBase.SiegelStep.latMean_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:09:28.676214+00:00
-- url     : https://prove2.me/submissions/3b3382f7-ab96-488c-b649-08c719b3e432

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_32.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlVolEqTsumSlabVol
import Definitions.hex_33.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDualStatement
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableTranslatedLatticeFunctionsStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_46.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanCovolumeFunctionStatement
import Definitions.hex_4e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanTraceFormDualLatticeStatement
import Definitions.hex_5a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PoissonSummationInfinitePlaceGaussianLatticeStatement
import Definitions.hex_b4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanSumNonzeroUnfoldStatement
import Definitions.hex_83.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeSiegelStep
import Theorems.hex_16.hex_46.Thm_GlobalTheory_FlagBase_SiegelStep_ae_detNorm_pos
import Theorems.hex_fc.hex_ec.Thm_GlobalTheory_FlagBase_MeanCov_ae_detNorm_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.SiegelStep
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
namespace GlobalTheory.FlagBase.SiegelStep
theorem _root_.solution (hj : 1 ≤ j) {F G : Submodule ℤ (VecInf E j) → ENNReal}
    (h : ∀ Λ : Submodule (𝓞 E) (Fin j → E), Submodule.IsLattice E Λ → ∀ g, 0 < detNorm E j g →
      F (latAt E j Λ g) = G (latAt E j Λ g)) : latMean E j F = latMean E j G := by
  unfold latMean
  refine tsum_congr fun c => ?_
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [ae_detNorm_pos E j hj] with g hg using h _ (Quot.out c).2 g hg
end GlobalTheory.FlagBase.SiegelStep
