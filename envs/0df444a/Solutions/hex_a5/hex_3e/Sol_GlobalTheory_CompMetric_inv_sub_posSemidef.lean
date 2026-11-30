-- Prove2me | solution 1 for GlobalTheory.CompMetric.inv_sub_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:04:42.687046+00:00
-- url     : https://prove2.me/submissions/3b0730aa-cad4-41db-9166-8dff2da5577a

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_StarInvMulVecDotProductMulVecInvMulVec
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Theorems.hex_30.hex_59.Thm_GlobalTheory_inv_le_inv_of_posDef_of_le
import Theorems.hex_f2.hex_7b.Thm_GlobalTheory_inv_real_smul_of_posDef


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
theorem _root_.solution {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} {c : ℝ} (hc : 0 < c)
    (hA : A.PosDef) (hB : B.PosDef) (h : (((c : ℂ) • B) - A).PosSemidef) :
    (((c : ℂ) • A⁻¹) - B⁻¹).PosSemidef := by
  have h' : A ≤ c • B := by
    rw [Matrix.le_iff, RCLike.real_smul_eq_coe_smul (K := ℂ)]; exact h
  have h1 := GlobalTheory.inv_le_inv_of_posDef_of_le hA h'
  rw [GlobalTheory.inv_real_smul_of_posDef hB hc.ne'] at h1
  have h2 := (Matrix.le_iff.mp h1).smul hc.le
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ)] at h2
  exact h2
end GlobalTheory.CompMetric
