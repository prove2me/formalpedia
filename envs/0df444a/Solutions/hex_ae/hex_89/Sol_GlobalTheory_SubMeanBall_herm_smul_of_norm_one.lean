-- Prove2me | solution 1 for GlobalTheory.SubMeanBall.herm_smul_of_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:54.719458+00:00
-- url     : https://prove2.me/submissions/1406f5a3-56a5-4cc6-b3f1-2297adaba56b

import Mathlib
import Definitions.hex_80.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValueHolomorphicEllipsoid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
open GlobalTheory GlobalTheory.SubMeanBall
namespace GlobalTheory.SubMeanBall
theorem _root_.solution {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (hc : ‖c‖ = 1)
    (w : Fin g → ℂ) :
    (c • w) ⬝ᵥ Hm.mulVec (star (c • w)) = w ⬝ᵥ Hm.mulVec (star w) := by
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul]
  have : star c * c = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  rw [this, one_smul]
end GlobalTheory.SubMeanBall
