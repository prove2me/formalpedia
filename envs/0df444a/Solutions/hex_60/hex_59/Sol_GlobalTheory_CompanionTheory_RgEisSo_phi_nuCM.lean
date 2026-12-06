-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisSo.phi_nuCM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:26:27.003138+00:00
-- url     : https://prove2.me/submissions/85b23c18-4092-4ac2-b4da-7b1d790cc4da

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_41.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtensionEmbeddingAlgebraMapOfTotallyReal
import Theorems.hex_ac.hex_4d.Thm_GlobalTheory_CompanionTheory_RgEisSo_extensionEmbedding_algebraMap_of_totallyReal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_50.hex_9b.Thm_GroundTheory_BlockD_ThmBHecke_adeleEquiv_algebraMap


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
theorem _root_.solution (σ : E →ₐ[F] E) (χ : Chr F E) (hF : IsTotallyReal F) (w : InfinitePlace E) (x : 𝔸[F]) :
    (adCM σ χ).φ w (nuCM F E x) = (adStd F).φ (w.comap (algebraMap F E)) x := by
  have h : eqv F E (nuCM F E x) = GroundTheory.Global.AdeleBaseChange.adeleMap F E x :=
    GroundTheory.BlockD.ThmBHecke.adeleEquiv_algebraMap x
  show extensionEmbedding w (GroundTheory.Automorphic.Reduction.infEval w (eqv F E (nuCM F E x))) =
    extensionEmbedding _ (GroundTheory.Automorphic.Reduction.infEval _ x)
  rw [h]
  exact extensionEmbedding_algebraMap_of_totallyReal hF w _
end GlobalTheory.CompanionTheory.RgEisSo
