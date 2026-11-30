-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.Mf_Z
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:17:12.712653+00:00
-- url     : https://prove2.me/submissions/59864d6b-e12b-4eb8-8967-38bd2c328707

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_fb.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SqrtDivMulEqSqrtMul
import Theorems.hex_96.hex_32.Thm_Formalism_FourierDecayAlt_P_PBI_Mf_last

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} (T T' : ℝ) (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution (hdet : Zm.det ≠ 0) (b c : Fin (r + 1)) :
    ∑ a : Fin r, Mf T T' Zm a.castSucc b * conj (Zm a.castSucc c) = Km T T' Zm c b := by
  have hdetU : IsUnit Zm.det := isUnit_iff_ne_zero.mpr hdet
  have hfull : ∑ a : Fin (r + 1), Mf T T' Zm a b * conj (Zm a c) = Km T T' Zm c b := by
    have h1 : (Zmᴴ * Mf T T' Zm) c b = Km T T' Zm c b := by
      unfold Mf
      rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ hdetU,
        Matrix.conjTranspose_one, Matrix.one_mul]
    rw [← h1, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Matrix.conjTranspose_apply, Complex.star_def]
    ring
  rw [← hfull, Fin.sum_univ_castSucc, Mf_last T T' Zm hdet b, zero_mul, add_zero]
end Formalism.FourierDecayAlt.P.PBI
