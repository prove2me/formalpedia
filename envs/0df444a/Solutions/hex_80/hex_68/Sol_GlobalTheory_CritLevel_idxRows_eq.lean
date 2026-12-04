-- Prove2me | solution 1 for GlobalTheory.CritLevel.idxRows_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:22:29.899414+00:00
-- url     : https://prove2.me/submissions/f085b5d9-41e5-42dc-a1f9-185e0877f344

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_86.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelPrimeSplitsCompletelyInCmField
import Definitions.hex_07.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinprodPlacesOverTypePrimesSplit
import Definitions.hex_67.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalIndicesColumnRowLevelsExact
import Definitions.hex_a7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StdLatIsOrthoLatticeAndMassProperties
import Definitions.hex_03.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdSubEqProdFactorial
import Definitions.hex_ce.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowHCParameterIsHCParamAndFormalDegreePos
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFdegSmulOfIsDS
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiscreteSeriesFormalDegreeProduct
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_4f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsWordLetters
import Theorems.hex_aa.hex_bc.Thm_GlobalTheory_ColClassCompare_split_g_iff
import Theorems.hex_0b.hex_5f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitColumnClasses_splitsCompletely_g
import Theorems.hex_a8.hex_fb.Thm_GlobalTheory_TypedPlacesProduct_finprod_typed_places


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.CritLevel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CritLevel
theorem _root_.solution (D : D7) : LocalBesselAndTopKernel.idxRows D =
    Sz.rowIdx D.R.k D.R.rS (D.host.g 0) ^ D.R.f * Sz.rowIdx D.R.k D.R.rS (D.host.g 1) ^ D.R.f := by
  have hS : ∀ i, StandardLattice.SplitsF D (D.host.g i) := fun i =>
    (GlobalTheory.ColClassCompare.split_g_iff D i).2 (GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses.splitsCompletely_g D i)
  have hp := GlobalTheory.TypedPlacesProduct.finprod_typed_places D
    (fun x => LocalBesselAndTopKernel.cardGL x D.R.r / (x ^ LocalBesselAndTopKernel.dimNS D * x ^ (D.R.k * (D.R.k - 1) / 2))) hS
  have hr : D.R.k + 2 * D.R.rS + 1 = D.R.r := by have := dimS_eq D.R; omega
  unfold Sz.rowIdx
  rw [hr]
  exact hp
end GlobalTheory.CritLevel
