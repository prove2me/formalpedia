-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwaRinv.measurable_beta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:40:23.81315+00:00
-- url     : https://prove2.me/submissions/6f4e90fd-6a6e-4b89-9e94-be649bb51f60

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_6c.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gauge
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Definitions.hex_80.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralIwasawaRightInvariant
import Theorems.hex_47.hex_2b.Thm_GlobalTheory_CompanionTheory_IwaRinv_measurable_secX
import Theorems.hex_5b.hex_23.Thm_GlobalTheory_CompanionTheory_IwaRinv_measurableSet_integers
import Theorems.hex_be.hex_20.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_secondCountable_GL2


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaRinv
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
attribute [local instance] GlobalTheory.CompanionTheory.IwaHaar.secondCountable_units GlobalTheory.CompanionTheory.LocalTestVectors.secondCountable_GL2
  GlobalTheory.CompanionTheory.IwaHaar.haar_inst GlobalTheory.CompanionTheory.IwaHaar.right_inst
namespace GlobalTheory.CompanionTheory.IwaRinv
theorem _root_.solution (ψ : AddChar F Circle) : Measurable (beta ψ) :=
  (measurable_const.indicator measurableSet_integers).comp measurable_secX
end GlobalTheory.CompanionTheory.IwaRinv
