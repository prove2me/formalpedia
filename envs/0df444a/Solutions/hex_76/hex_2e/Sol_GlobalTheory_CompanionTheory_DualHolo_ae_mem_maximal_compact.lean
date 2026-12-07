-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualHolo.ae_mem_maximal_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:52:28.242796+00:00
-- url     : https://prove2.me/submissions/499c1707-103e-4790-95e7-931bfe4149a6

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_eb.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnLaplaceIntegralRightHalfStatement
import Definitions.hex_34.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableModulusPowOnBoundedUnitsStatement
import Definitions.hex_e2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWhittakerIwasawaCoordinatesStatement
import Definitions.hex_cb.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDualRankinSelbergIntegrandStatement
import Definitions.hex_9b.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnZetaGL3GL2Dual
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL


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
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.DualHolo
theorem _root_.solution (ψ : AddChar F Circle) [SFinite ((Ad3.LFS.hG ψ).restrict (GL2LocalData.K2 F))] :
    ∀ᵐ p ∂GL2LocalData.mIw ψ, p.2.2 ∈ GL2LocalData.K2 F := by
  have hKm : MeasurableSet (GL2LocalData.K2 F) := (GLnLocal.isCompact_integralGL F 2).isClosed.measurableSet
  have h0 : ∀ᵐ k ∂((Ad3.LFS.hG ψ).restrict (GL2LocalData.K2 F)), k ∈ GL2LocalData.K2 F := ae_restrict_mem hKm
  have h1 : ∀ᵐ z ∂((multHaar F).prod ((Ad3.LFS.hG ψ).restrict (GL2LocalData.K2 F))), z.2 ∈ GL2LocalData.K2 F :=
    Measure.quasiMeasurePreserving_snd.ae h0
  exact Measure.quasiMeasurePreserving_snd.ae h1
end GlobalTheory.CompanionTheory.DualHolo
