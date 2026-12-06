-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisSo.extensionEmbedding_algebraMap_of_totallyReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:47:37.953573+00:00
-- url     : https://prove2.me/submissions/c71d619a-af18-4c86-8c31-18a25f0f79cf

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_41.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtensionEmbeddingAlgebraMapOfTotallyReal
import Theorems.hex_51.hex_3a.Thm_GlobalTheory_CompanionTheory_RgEisSo_embedding_algebraMap_of_totallyReal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_24.hex_fa.Thm_GlobalTheory_ThK_Dbl_An_BC_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped NumberField.AdeleRing NumberField.LiesOver TensorProduct
open PositivityTheory.RgEis PositivityTheory.RgEis.So
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisSo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.RgEisSo
theorem _root_.solution (hF : IsTotallyReal F) (w : InfinitePlace E)
    (z : (w.comap (algebraMap F E)).Completion) :
    extensionEmbedding w (algebraMap (w.comap (algebraMap F E)).Completion w.Completion z) =
      extensionEmbedding (w.comap (algebraMap F E)) z := by
  have h := (denseRange_coe (v := w.comap (algebraMap F E))).equalizer
    (g := fun z => extensionEmbedding w (algebraMap (w.comap (algebraMap F E)).Completion w.Completion z))
    (h := fun z => extensionEmbedding (w.comap (algebraMap F E)) z)
    ((isometry_extensionEmbedding w).continuous.comp LiesOver.continuous_completionMap)
    (isometry_extensionEmbedding _).continuous (funext fun k => ?_)
  · exact congrFun h z
  · have e := LiesOver.completionMap_coe (v := w.comap (algebraMap F E)) (w := w) k
    show extensionEmbedding w (LiesOver.completionMap (k : (w.comap (algebraMap F E)).Completion)) =
      extensionEmbedding (w.comap (algebraMap F E)) (k : (w.comap (algebraMap F E)).Completion)
    rw [e, extensionEmbedding_coe, extensionEmbedding_coe]
    exact embedding_algebraMap_of_totallyReal hF w _
end GlobalTheory.CompanionTheory.RgEisSo
