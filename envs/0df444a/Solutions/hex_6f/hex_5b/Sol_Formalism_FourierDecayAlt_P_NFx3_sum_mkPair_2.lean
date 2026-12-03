-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx3.sum_mkPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:04:08.316968+00:00
-- url     : https://prove2.me/submissions/edc78f99-f645-43c8-8b32-4215655c1434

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
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} (t : Finset ι) (a b : ι → Module.End ℂ V) :
    ∑ i ∈ t, Q.mkP (a i) (b i) = Q.mkP (∑ i ∈ t, a i) (∑ i ∈ t, b i) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · simp only [Finset.sum_empty]
    rfl
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, ih]
    rfl
end Formalism.FourierDecayAlt.P.NFx3
