-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR.int4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:34.530485+00:00
-- url     : https://prove2.me/submissions/edb542ed-1798-4866-9a9b-fa0a5f07d6b7

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_c9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialFourierInversion
import Definitions.hex_cf.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierTwistedIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR
theorem _root_.solution (f : X × X × X × X → ℂ) (hf : Integrable f (μ.prod (μ.prod (μ.prod μ)))) :
    ∫ q, f q ∂(μ.prod (μ.prod (μ.prod μ))) = ∫ x, ∫ y, ∫ z, ∫ w, f (x, y, z, w) ∂μ ∂μ ∂μ ∂μ := by
  rw [integral_prod _ hf]
  refine integral_congr_ae ?_
  filter_upwards [hf.prod_right_ae] with x hx
  rw [integral_prod _ hx]
  refine integral_congr_ae ?_
  filter_upwards [hx.prod_right_ae] with y hy
  exact integral_prod _ hy
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR
