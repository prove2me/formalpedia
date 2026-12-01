-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_PBM_herm_bvec_eI__f8843b1b11ed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T03:42:46.185968+00:00
-- url     : https://prove2.me/submissions/1f5bb5b5-88cb-403a-b9bd-47734238dd1b

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Theorems.hex_c7.hex_cd.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_herm_bvec_eI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k : ℕ}
theorem solution {r : ℕ} (v : Fin (2 * r + k + 1) → ℂ) (b : Fin r) :
    herm (Hpk k r) v (bvec (eI k r b)) = v (esI k r b) := by
  first
  | exact Formalism.FourierDecayAlt.P.SignAntidiagonal.herm_bvec_eI
  | exact @Formalism.FourierDecayAlt.P.SignAntidiagonal.herm_bvec_eI
  | (apply Formalism.FourierDecayAlt.P.SignAntidiagonal.herm_bvec_eI <;> first | assumption | infer_instance)
  | simpa using Formalism.FourierDecayAlt.P.SignAntidiagonal.herm_bvec_eI
  | (intros; apply Formalism.FourierDecayAlt.P.SignAntidiagonal.herm_bvec_eI <;> first | assumption | infer_instance)
  | (intros; simp_all [Formalism.FourierDecayAlt.P.SignAntidiagonal.herm_bvec_eI])
