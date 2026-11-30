-- Prove2me | solution 1 for GlobalTheory.DetSqrtCover.isHaarMeasure_map_covU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:20:14.144128+00:00
-- url     : https://prove2.me/submissions/98fddcd6-4456-4045-9149-dd73b7ef9ee1

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Theorems.hex_8d.hex_58.Thm_GlobalTheory_DetSqrtCover_continuous_covU
import Theorems.hex_7e.hex_93.Thm_GlobalTheory_DetSqrtCover_surjective_covU
import Theorems.hex_7d.hex_89.Thm_GlobalTheory_DetSqrtCover_isProperMap_covU
import Theorems.hex_92.hex_50.Thm_GlobalTheory_RealPar_SqInt_continuous_covU
import Theorems.hex_a2.hex_3f.Thm_GlobalTheory_RealPar_SqInt_isProperMap_covU
import Theorems.hex_c8.hex_8a.Thm_GlobalTheory_RealPar_SqInt_surjective_covU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory Matrix
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.DetSqrtCover
variable {p q : ℕ}
namespace GlobalTheory.DetSqrtCover
theorem _root_.solution (T : GrpData p q) : (T.haar.map T.covU).IsHaarMeasure := by
  haveI : IsTopologicalGroup (UpqT p q) := inferInstanceAs (IsTopologicalGroup (Formalism.UG.Upq p q))
  haveI : BorelSpace (UpqT p q) := ⟨rfl⟩
  haveI : T2Space (UpqT p q) := inferInstanceAs (T2Space (Formalism.UG.Upq p q))
  haveI : LocallyCompactSpace (UpqT p q) :=
    (UpqUnimodular.modelEquiv p q).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  exact Measure.isHaarMeasure_map T.haar (covHom T) (continuous_covU T) (surjective_covU T)
    (isProperMap_iff_tendsto_cocompact.1 (isProperMap_covU T)).2
end GlobalTheory.DetSqrtCover
