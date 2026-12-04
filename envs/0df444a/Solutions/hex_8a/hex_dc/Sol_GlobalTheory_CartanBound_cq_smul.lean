-- Prove2me | solution 1 for GlobalTheory.CartanBound.cq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:53:47.763288+00:00
-- url     : https://prove2.me/submissions/8718a86b-2499-4502-8c50-9b5b3d7e6b9a

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_af.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanCommutingIsometriesBounded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.CartanBound
open Matrix
namespace GlobalTheory.CartanBound
theorem _root_.solution {n : ℕ} (M θ : Matrix (Fin n) (Fin n) ℂ) (r : ℝ) (x : Fin n → ℂ) :
    cq M θ ((r : ℂ) • x) = r ^ 2 * cq M θ x := by
  unfold cq
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]
  ring
end GlobalTheory.CartanBound
