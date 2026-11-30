-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.embG_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:03:59.330286+00:00
-- url     : https://prove2.me/submissions/51b0acdf-a87b-4ee4-bbf9-fd810a150138

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Theorems.hex_d0.hex_5f.Thm_Formalism_FourierDecayAlt_P_B2x2_lev_mul
import Theorems.hex_17.hex_f9.Thm_Formalism_FourierDecayAlt_P_B2x2_lev_one
import Theorems.hex_d5.hex_3d.Thm_Formalism_FourierDecayAlt_P_B2x5_lev_mul
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x5_lev_one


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
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (y : B.Mat k ρ) (hy : IsUnit y.det) : (U.embG k j ρ y)⁻¹ = U.embG k j ρ y⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← lev_eq_embG, ← lev_eq_embG, ← lev_mul, Matrix.mul_nonsing_inv _ hy, lev_one]
end Formalism.FourierDecayAlt.P.PBM
