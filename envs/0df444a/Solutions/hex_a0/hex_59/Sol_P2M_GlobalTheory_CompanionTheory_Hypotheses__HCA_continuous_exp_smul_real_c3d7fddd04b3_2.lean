-- Prove2me | solution 2 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_continuous_exp_smul_real_c3d7fddd04b3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:29:07.293351+00:00
-- url     : https://prove2.me/submissions/98142702-444a-4773-bb6a-1f9d09600e1c

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticVectorExponentialSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
theorem solution {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    Continuous fun t : ℝ => NormedSpace.exp (t • X) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold NormedSpace.exp; first | fun_prop | continuity | measurability | simp_all | aesop)
