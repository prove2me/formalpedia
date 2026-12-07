-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualHolo.exponents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:52:30.03763+00:00
-- url     : https://prove2.me/submissions/172f67f4-755a-4b12-94f0-02dc93410b76

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_eb.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnLaplaceIntegralRightHalfStatement
import Definitions.hex_34.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableModulusPowOnBoundedUnitsStatement
import Definitions.hex_e2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWhittakerIwasawaCoordinatesStatement
import Definitions.hex_cb.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDualRankinSelbergIntegrandStatement
import Definitions.hex_9b.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnZetaGL3GL2Dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualHolo
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.DualHolo
theorem _root_.solution {A B σ ε : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (A * B) ^ (1 - ε) * A ^ (1 / 2 - ε) * A ^ (-(3 / 2) : ℝ) * B ^ (-1 : ℝ) * (A ^ σ * B ^ (2 * σ)) =
      A ^ (σ - 2 * ε) * B ^ (2 * σ - ε) := by
  have e1 : A ^ (σ - 2 * ε) = A ^ (1 - ε) * A ^ (1 / 2 - ε) * A ^ (-(3 / 2) : ℝ) * A ^ σ := by
    rw [← Real.rpow_add hA, ← Real.rpow_add hA, ← Real.rpow_add hA]
    congr 1
    ring
  have e2 : B ^ (2 * σ - ε) = B ^ (1 - ε) * B ^ (-1 : ℝ) * B ^ (2 * σ) := by
    rw [← Real.rpow_add hB, ← Real.rpow_add hB]
    congr 1
    ring
  rw [e1, e2, Real.mul_rpow hA.le hB.le]
  ring
end GlobalTheory.CompanionTheory.DualHolo
