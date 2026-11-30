-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.detpos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:14:38.354476+00:00
-- url     : https://prove2.me/submissions/17db2fba-3d1c-42bf-b980-d3ed1c990ef9

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundary
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFourth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
theorem _root_.solution : ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℂ) (a : ℝ), 0 < a → (M - (a : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).PosSemidef → 0 < M.det.re := by
  intro k M a ha h
  have hp : (((a : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by exact_mod_cast ha)
  have e : M = (M - ((a : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)) + ((a : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    simp
  have hM : M.PosDef := by rw [e]; exact hp.posSemidef_add h
  exact (Complex.lt_def.1 hM.det_pos).1
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
