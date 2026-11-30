-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.aeval_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:52:32.333626+00:00
-- url     : https://prove2.me/submissions/9dfed2c3-1907-47d3-9c5c-ac4f0b367cd1

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution {A : Type*} [Ring A] [Algebra ℂ A] {T y : A} (h : Commute T y) (p : ℂ[X]) :
    Commute (aeval T p) y := by
  refine Polynomial.induction_on' p (fun p q hp hq => ?_) (fun n a => ?_)
  · rw [map_add]
    exact hp.add_left hq
  · rw [Polynomial.aeval_monomial]
    exact Commute.mul_left (Algebra.commutes a y) (h.pow_left n)
end Formalism.FourierDecayAlt.P.NFx3
