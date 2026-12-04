-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.exists_test_bump
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:29:48.708268+00:00
-- url     : https://prove2.me/submissions/2af3a94a-a263-4659-8f23-0eadafb3d0b1

import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Definitions.hex_c6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationScalesHeisenbergMeasure
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Definitions.hex_85.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGBetaInfAbs
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
open Formalism.FourierDecayAlt.B
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
theorem _root_.solution {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    ∃ w : ℝ → ℝ, IsTest w ∧ (∫ x, w x) = 1 ∧ (∀ x, 0 ≤ w x) ∧ ∀ x, w x ≠ 0 → dist x 1 < ρ := by
  let b : ContDiffBump (1 : ℝ) := ⟨ρ / 2, ρ, by linarith, by linarith⟩
  have hb : b.rOut = ρ := rfl
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed, ?_⟩, b.integral_normed,
    fun x => b.nonneg_normed x, fun x hx => ?_⟩
  · rw [b.tsupport_normed_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, hb] at hx
    have h1 := (abs_le.1 hx).1
    show (0 : ℝ) < x
    linarith
  · have : x ∈ Function.support (b.normed volume) := hx
    rw [b.support_normed_eq, Metric.mem_ball, hb] at this
    exact this
end Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
