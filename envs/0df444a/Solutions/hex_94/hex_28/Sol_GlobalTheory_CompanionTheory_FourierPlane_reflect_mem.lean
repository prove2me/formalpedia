-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FourierPlane.reflect_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:50:26.279253+00:00
-- url     : https://prove2.me/submissions/260307a1-b681-41f0-a14f-7276399d699a

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Definitions.hex_ea.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationNinthHypothesis
import Theorems.hex_d4.hex_46.Thm_GroundTheory_Automorphic_Spherical_Bdd_neg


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
omit [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.FourierPlane
theorem _root_.solution {a : F → ℂ} (ha : a ∈ schwartzBruhat F) : (fun x => a (-x)) ∈ schwartzBruhat F :=
  ⟨ha.1.comp_continuous continuous_neg, ha.2.comp_homeomorph (Homeomorph.neg F)⟩
end GlobalTheory.CompanionTheory.FourierPlane
