-- Prove2me | solution 1 for GlobalTheory.T.linearIndependent_coefficient_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:18:59.944761+00:00
-- url     : https://prove2.me/submissions/69356bf7-eab2-4fba-ad8b-d95eba7050cd

import Mathlib
import Definitions.hex_5c.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LinearIndependentCoefficientNormBound
import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_cd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LinearIndependentCoefficientNormBoundStatement
import Theorems.hex_c9.hex_c2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Coord_sum_abs_coord_le_mnorm_64ab04cd0e81


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n d : ℕ} (b : Fin d → Matrix (Fin n) (Fin n) ℂ) (hli : LinearIndependent ℝ b), ∃ D : ℝ, 0 ≤ D ∧ ∀ r : Fin d → ℝ, ∑ i, |r i| ≤ D * mnorm (∑ i, r i • b i) := by
  first | exact @GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Coord.sum_abs_coord_le_mnorm | exact GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Coord.sum_abs_coord_le_mnorm | (intros; apply GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Coord.sum_abs_coord_le_mnorm <;> assumption)
end _root_.GlobalTheory.T
