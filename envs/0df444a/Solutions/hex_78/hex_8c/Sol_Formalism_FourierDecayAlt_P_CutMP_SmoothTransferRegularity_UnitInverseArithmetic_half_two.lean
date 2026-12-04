-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.UnitInverseArithmetic.half_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:55:40.135132+00:00
-- url     : https://prove2.me/submissions/2494aff3-7413-4d16-85d2-b147a4afdc1a

import Definitions.hex_83.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction0
import Definitions.hex_d4.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CayleyAlgebraicHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.UnitInverseArithmetic
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.UnitInverseArithmetic
theorem _root_.solution : ((2 : ℂ)⁻¹) • ((1 : Matrix n n ℂ) + 1) = 1 := by
  rw [← two_smul ℂ (1 : Matrix n n ℂ), smul_smul]; norm_num
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.UnitInverseArithmetic
