-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.CellFubini.integral_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:48:32.047182+00:00
-- url     : https://prove2.me/submissions/e85401d6-c87f-4567-9cfc-c4e4749e9a3c

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_95.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralGL2EqFiberCoordinates
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_6e.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftRightPartialFourierIntegralEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.CellFubini
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.CellFubini
theorem _root_.solution {ψ : AddChar F Circle} {G : (Fin 2 → F) × F × F → ℂ}
    (hG : Integrable G (GJTwo.cM ψ)) :
    ∫ p, G p ∂GJTwo.cM ψ =
      ∫ r, ∫ y, ∫ x, G (r, x, y) ∂selfDualMeasure ψ ∂selfDualMeasure ψ ∂LFS.vol2 ψ := by
  haveI : SigmaFinite (LFS.vol2 ψ) := by unfold LFS.vol2; infer_instance
  rw [GJTwo.cM] at hG
  rw [GJTwo.cM, integral_prod _ hG]
  refine integral_congr_ae ?_
  filter_upwards [hG.prod_right_ae] with r hr
  exact integral_prod_symm _ hr
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.CellFubini
