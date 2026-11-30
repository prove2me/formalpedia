-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.typ_proj_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:48:19.070825+00:00
-- url     : https://prove2.me/submissions/da8020ac-6e6a-4419-af1e-4b49d852e9d7

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
namespace Formalism.FourierDecayAlt.P.Topx1
theorem _root_.solution {n : ℕ} (E : Fin n → Fin n → Module.End ℂ W) (K : Submodule ℂ W)
    (hst : ∀ a b, ∀ v ∈ K, E a b v ∈ K) (hadj : ∀ a b (v v' : W), inner ℂ (E a b v) v' = inner ℂ v (E b a v'))
    (a b : Fin n) (x : W) : K.starProjection (E a b x) = E a b (K.starProjection x) := by
  have hP : K.starProjection x ∈ K := by
    first
    | exact K.starProjection_apply_mem x
    | exact (K.orthogonalProjection x).2
  have hQ : x - K.starProjection x ∈ Kᗮ := by
    first
    | exact K.sub_starProjection_mem_orthogonal x
    | exact Submodule.sub_starProjection_mem_orthogonal x
    | exact Submodule.sub_orthogonalProjection_mem_orthogonal x
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hst a b _ hP)
  intro w hw
  rw [show E a b x - E a b (K.starProjection x) = E a b (x - K.starProjection x) from (map_sub _ _ _).symm, hadj]
  exact Submodule.inner_left_of_mem_orthogonal (hst b a w hw) hQ
end Formalism.FourierDecayAlt.P.Topx1
