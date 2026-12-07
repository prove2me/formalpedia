-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp.bound_of_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:46:44.103112+00:00
-- url     : https://prove2.me/submissions/51c40ec7-8459-4e32-a0d0-d334cf092131

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_c9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialFourierInversion
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierSupportBounded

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
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp
theorem _root_.solution {a b c d S R₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : a + b ≤ S) (hR : 0 ≤ R₀)
    (hc : c ≤ R₀) (hd : d ≤ R₀) : a * c + b * d ≤ S * R₀ := by
  have h1 : a * c ≤ a * R₀ := mul_le_mul_of_nonneg_left hc ha
  have h2 : b * d ≤ b * R₀ := mul_le_mul_of_nonneg_left hd hb
  have h3 : (a + b) * R₀ ≤ S * R₀ := mul_le_mul_of_nonneg_right hS hR
  nlinarith
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp
