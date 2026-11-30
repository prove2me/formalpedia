-- Prove2me | solution 1 for GlobalTheory.CompMetric.det_re_le_of_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:04:37.87333+00:00
-- url     : https://prove2.me/submissions/5e660b91-0573-48ff-af24-f1bdeb258bc3

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_StarInvMulVecDotProductMulVecInvMulVec
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Theorems.hex_ec.hex_82.Thm_GlobalTheory_conjTranspose_mul_mul_le_of_le
import Theorems.hex_f9.hex_e5.Thm_GlobalTheory_re_det_le_re_det_of_posSemidef_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder Matrix MatrixOrder
open GlobalTheory GlobalTheory.CompMetric
namespace GlobalTheory.CompMetric
theorem _root_.solution {n k : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hA : A.PosDef) (h : (((c : ℂ) • B) - A).PosSemidef) (P : Matrix (Fin n) (Fin k) ℂ) :
    (P.conjTranspose * A * P).det.re ≤ c ^ k * (P.conjTranspose * B * P).det.re := by
  have h' : A ≤ c • B := by
    rw [Matrix.le_iff, RCLike.real_smul_eq_coe_smul (K := ℂ)]; exact h
  have h1 := GlobalTheory.conjTranspose_mul_mul_le_of_le h' P
  have h2 := GlobalTheory.re_det_le_re_det_of_posSemidef_of_le
    (hA.posSemidef.conjTranspose_mul_mul_same P) h1
  rw [Matrix.mul_smul, Matrix.smul_mul, RCLike.real_smul_eq_coe_smul (K := ℂ), det_smul,
    Fintype.card_fin] at h2
  simpa [← Complex.ofReal_pow, Complex.re_ofReal_mul] using h2
end GlobalTheory.CompMetric
