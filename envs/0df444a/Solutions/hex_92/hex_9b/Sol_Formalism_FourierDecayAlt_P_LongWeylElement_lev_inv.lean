-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LongWeylElement.lev_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T19:53:02.641107+00:00
-- url     : https://prove2.me/submissions/e3848594-a7c7-4a63-beef-ade5e71ec2f0

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_e4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianLeviVectorBaseOrthogonal
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Theorems.hex_49.hex_80.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_lev_one
import Theorems.hex_7b.hex_ab.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_lev_mul
import Theorems.hex_d0.hex_5f.Thm_Formalism_FourierDecayAlt_P_B2x2_lev_mul
import Theorems.hex_17.hex_f9.Thm_Formalism_FourierDecayAlt_P_B2x2_lev_one
import Theorems.hex_d5.hex_3d.Thm_Formalism_FourierDecayAlt_P_B2x5_lev_mul
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x5_lev_one
import Theorems.hex_c7.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x9_lev_mul
import Theorems.hex_02.hex_1d.Thm_Formalism_FourierDecayAlt_P_B2x9_lev_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.REAL
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LongWeylElement
variable {k r r' : ℕ}
namespace Formalism.FourierDecayAlt.P.LongWeylElement
theorem _root_.solution (n : Mat k r') (hn : IsUnit n.det) : ιLev k 1 r' n⁻¹ = (ιLev k 1 r' n)⁻¹ := by
  have h1 : ιLev k 1 r' n * ιLev k 1 r' n⁻¹ = 1 := by
    rw [← lev_mul, Matrix.mul_nonsing_inv n hn, lev_one]
  exact (Matrix.inv_eq_right_inv h1).symm
end Formalism.FourierDecayAlt.P.LongWeylElement
