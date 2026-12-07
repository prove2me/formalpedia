-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FourierPlane.integral_plane_measure_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:51:24.627277+00:00
-- url     : https://prove2.me/submissions/8546cacc-fe83-4ab7-8806-dc5f78043c7e

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Definitions.hex_ea.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationNinthHypothesis
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FourierPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.FourierPlane
theorem _root_.solution (ψ : AddChar F Circle) (f : (Fin 2 → F) → ℂ) :
    ∫ y, f y ∂LFS.vol2 ψ =
      ∫ p : F × F, f ![p.1, p.2] ∂(selfDualMeasure ψ).prod (selfDualMeasure ψ) :=
  ((measurePreserving_finTwoArrow (selfDualMeasure ψ)).symm.integral_comp' f).symm
end GlobalTheory.CompanionTheory.FourierPlane
