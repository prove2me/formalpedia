-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.xuv_inLie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:42:05.90214+00:00
-- url     : https://prove2.me/submissions/35082ace-f147-4abd-bef3-aeb8eccd47b5

import Definitions.hex_9a.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymDefs
import Definitions.hex_e0.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymExp
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
theorem _root_.solution (u v : Fin (2 * r + k + 1) → ℂ) : B.inLie k r (Xuv k r u v) := by
  have hH : (Hpk k r)ᴴ = Hpk k r := (hpkFacts k r).1
  have e1 : star (Hpk k r *ᵥ u) = star u ᵥ* Hpk k r := by rw [Matrix.star_mulVec, hH]
  have e2 : star (Hpk k r *ᵥ v) = star v ᵥ* Hpk k r := by rw [Matrix.star_mulVec, hH]
  unfold B.inLie Xuv
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_vecMulVec, Matrix.conjTranspose_vecMulVec,
    star_star, star_star, Matrix.sub_mul, Matrix.mul_sub, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul,
    Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, e1, e2]
  abel
end Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
