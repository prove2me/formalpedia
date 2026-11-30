-- Prove2me | solution 1 for GlobalTheory.GalTheta.Avg.im_nsmul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:14:39.755629+00:00
-- url     : https://prove2.me/submissions/5f031df5-e5dc-4d5b-8f03-34765f62b347

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_26.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNonzeroThetaOfFiniteLevelAverage
import Theorems.hex_0e.hex_b7.Thm_GlobalTheory_GalTheta_Avg_im_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.GalTheta
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.GalTheta GlobalTheory.GalTheta.Avg
variable (D : D7) (T : Tor D) {N N' : ℕ}
namespace GlobalTheory.GalTheta.Avg
theorem _root_.solution (c : ℕ) (x y : VC D N N') : (Hf D T x (c • y)).im = c * (Hf D T x y).im := by
  rw [← im_smul_right, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul]
end GlobalTheory.GalTheta.Avg
