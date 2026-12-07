-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg.isClosed_ballS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:49:53.079554+00:00
-- url     : https://prove2.me/submissions/e6fdf4f7-df38-4536-b63e-2ad54269e1b4

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_6c.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gauge
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
import Definitions.hex_fd.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerBoundOnBoundedRows
import Definitions.hex_84.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIntegralDominatedBound
import Theorems.hex_7f.hex_aa.Thm_GroundTheory_LocalField_continuous_modulus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2ZetaUnfolding
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2ZetaUnfolding GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg
theorem _root_.solution (R : ℝ) : IsClosed (ballS R : Set F) :=
  isClosed_le (NNReal.continuous_coe.comp continuous_modulus) continuous_const
end GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg
