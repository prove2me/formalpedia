-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.rds_mat_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:58:28.617523+00:00
-- url     : https://prove2.me/submissions/d1950ea4-92e6-424a-83a5-80bd8f995f15

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {A : Type} [Ring A] [Algebra ℂ A] (S : Subalgebra ℂ A)
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution {M N : Matrix (Fin 2) (Fin 2) A} (hM : ∀ i j, M i j ∈ S) (hN : ∀ i j, N i j ∈ S) :
    ∀ i j, (M * N) i j ∈ S := fun i j => by
  rw [Matrix.mul_apply]; exact S.sum_mem fun l _ => S.mul_mem (hM i l) (hN l j)
end Formalism.FourierDecayAlt.P.CutSE
