-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisSo.bInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:39:58.667388+00:00
-- url     : https://prove2.me/submissions/ffa4726c-01bd-4461-a16e-ff716bf716a0

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_41.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtensionEmbeddingAlgebraMapOfTotallyReal
import Theorems.hex_60.hex_59.Thm_GlobalTheory_CompanionTheory_RgEisSo_phi_nuCM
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
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped NumberField.AdeleRing NumberField.LiesOver TensorProduct
open PositivityTheory.RgEis PositivityTheory.RgEis.So
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisSo
namespace GlobalTheory.CompanionTheory.RgEisSo
theorem _root_.solution : BInf := by
  intro F E _ _ _ _ _ σ χ c hcm _ _ _
  haveI : IsTotallyReal F := hcm.1
  refine ⟨fun w => ⟨w.comap (algebraMap F E), fun x => phi_nuCM σ χ hcm.1 w x⟩, fun v => ?_⟩
  obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (k := F) (K := E) v
  exact ⟨w, fun x => phi_nuCM σ χ hcm.1 w x⟩
end GlobalTheory.CompanionTheory.RgEisSo
