-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC.sub_upper_mem
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:27:28.45064+00:00
-- url     : https://prove2.me/submissions/9493be07-8fab-492a-9bfc-04bbe8a5523d

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
theorem _root_.solution (u : G.UT (r + 1) → ℂ) :
    (G.upper u).submatrix Fin.castSucc Fin.castSucc ∈ C2.UTset r  := by
  constructor
  · intro i j hij
    rw [Matrix.submatrix_apply]
    unfold Formalism.FourierDecayAlt.G.upper Formalism.FourierDecayAlt.G.strictUpper
    rw [Matrix.add_apply, Matrix.one_apply_ne (fun e => by exact absurd (Fin.castSucc_injective _ e) hij.ne'), Matrix.of_apply, dif_neg (not_lt.2 (Fin.castSucc_lt_castSucc_iff.2 hij).le), add_zero]
  · intro i
    rw [Matrix.submatrix_apply]
    unfold Formalism.FourierDecayAlt.G.upper Formalism.FourierDecayAlt.G.strictUpper
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply, dif_neg (lt_irrefl _), add_zero]

