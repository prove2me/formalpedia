-- Prove2me | solution 1 for PI.QnHermHaar.HermitianAdjointLemmas.supp_mulh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T10:13:01.207898+00:00
-- url     : https://prove2.me/submissions/ae9d32df-ceed-4fa8-8036-ef816bbbff5e

import Definitions.hex_4e.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_Development
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_d8.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_ElementaryGeneratorAdjoint
import Theorems.hex_e9.hex_35.Thm_PI_QnHermHaar_HermitianAdjointLemmas_hpk_ct
import Theorems.hex_29.hex_ba.Thm_PI_QnHermHaar_HermitianAdjointLemmas_supp_ct
import Theorems.hex_45.hex_38.Thm_PI_QnHermHaar_HermitianAdjointLemmas_supp_hmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open PI PI.QnHermHaar
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
open PI.QnHermHaar.HermitianAdjointLemmas
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace PI.QnHermHaar.HermitianAdjointLemmas
theorem _root_.solution {i : Fin (r + 1)} {A : Mx k r} (hA : SuppV i A) : SuppV i (A * Hpk k r) := by
  have e : A * Hpk k r = (Hpk k r * Aᴴ)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hpk_ct]
  rw [e]
  exact supp_ct (supp_hmul (supp_ct hA))
end PI.QnHermHaar.HermitianAdjointLemmas
