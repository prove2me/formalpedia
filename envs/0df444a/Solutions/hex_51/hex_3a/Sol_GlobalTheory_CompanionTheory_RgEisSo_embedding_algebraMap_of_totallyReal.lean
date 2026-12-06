-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisSo.embedding_algebraMap_of_totallyReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:47:05.660888+00:00
-- url     : https://prove2.me/submissions/a38dc736-f085-4410-986a-6e64a09f6c92

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_41.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtensionEmbeddingAlgebraMapOfTotallyReal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
theorem _root_.solution (hF : IsTotallyReal F) (w : InfinitePlace E) (x : F) :
    w.embedding (algebraMap F E x) = (w.comap (algebraMap F E)).embedding x := by
  have hreal : ComplexEmbedding.IsReal (w.comap (algebraMap F E)).embedding :=
    InfinitePlace.isReal_iff.1 (IsTotallyReal.isReal _)
  have h : InfinitePlace.mk (w.embedding.comp (algebraMap F E)) =
      InfinitePlace.mk (w.comap (algebraMap F E)).embedding := by
    rw [InfinitePlace.mk_embedding, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
  rcases InfinitePlace.mk_eq_iff.1 h with h | h
  · exact congrArg (fun f : F →+* ℂ => f x) h
  · have h' : w.embedding.comp (algebraMap F E) = (w.comap (algebraMap F E)).embedding := by
      have h2 : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate (w.embedding.comp (algebraMap F E))) =
          w.embedding.comp (algebraMap F E) := star_star _
      rw [← h2, h]
      exact ComplexEmbedding.isReal_iff.1 hreal
    exact congrArg (fun f : F →+* ℂ => f x) h'
end GlobalTheory.CompanionTheory.RgEisSo
