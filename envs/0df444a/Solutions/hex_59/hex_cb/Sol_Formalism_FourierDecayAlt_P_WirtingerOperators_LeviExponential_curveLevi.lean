-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.curveLevi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:03:06.625356+00:00
-- url     : https://prove2.me/submissions/b3182b4f-ddd1-483b-9df1-440d3b1a7982

import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_3e.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwoApply
import Definitions.hex_8b.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SandwichApply
import Definitions.hex_17.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianPartLevi
import Theorems.hex_d0.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux4_mMap_mul_muP
import Theorems.hex_ba.hex_2e.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_exp_levi
import Theorems.hex_c1.hex_18.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_zfull_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
theorem solution : CurveLevi := by
  intro k r j hj Z τ γ x t
  rw [exp_levi hj]
  unfold x0
  have castProduct {k a b : ℕ} (e : a = b) (g g' : B.Mat k a) :
      D.castM e (g * g') = D.castM e g * D.castM e g' := by
    simp only [D.castM, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [← castProduct, Ux4.mMap_mul_muP, zfull_mul]
