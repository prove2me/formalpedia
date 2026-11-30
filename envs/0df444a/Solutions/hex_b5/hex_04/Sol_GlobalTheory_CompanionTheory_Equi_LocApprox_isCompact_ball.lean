-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Equi.LocApprox.isCompact_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:09:08.01061+00:00
-- url     : https://prove2.me/submissions/26dc1dbb-fd91-45b7-aadf-52f31f76dad9

import Mathlib
import Definitions.hex_0a.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetOff
import Definitions.hex_ca.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureLocalBallStatement
import Definitions.hex_89.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFactorSandwichApprox
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_74.hex_9a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherSide
import Definitions.hex_05.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantBoxApproximation
import Theorems.hex_c9.hex_59.Thm_GlobalTheory_CompanionTheory_Equi_LocApprox_isClosed_ball
import Theorems.hex_41.hex_9f.Thm_GlobalTheory_CompanionTheory_Mass_MeanV_Sandwich_ballV_subset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GlobalTheory.CompanionTheory.Equi
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Equi GlobalTheory.CompanionTheory.Equi.LocApprox
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Equi.LocApprox
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) : IsCompact (ballV v k) :=
  (Formalism.L2.S.S7.AdeleLC.isCompact_integers v).of_isClosed_subset (isClosed_ball v k)
    (GlobalTheory.CompanionTheory.Mass.MeanV.Sandwich.ballV_subset v k)
end GlobalTheory.CompanionTheory.Equi.LocApprox
