-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TBBx5.sqrt_mul_le_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:06:22.873286+00:00
-- url     : https://prove2.me/submissions/d947f145-e2ac-4056-999d-ca954b2a74d9

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_81.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftDegreeLemmas
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal ComplexOrder
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.TBBx5
theorem _root_.solution (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  have h0 : 0 ≤ (a + b) / 2 := by linarith
  rw [show (a + b) / 2 = Real.sqrt (((a + b) / 2) ^ 2) from (Real.sqrt_sq h0).symm]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a - b)])
end Formalism.FourierDecayAlt.P.TBBx5
