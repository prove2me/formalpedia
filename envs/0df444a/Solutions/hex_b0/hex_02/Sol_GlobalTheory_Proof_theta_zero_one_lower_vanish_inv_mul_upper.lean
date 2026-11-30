-- Prove2me | solution 1 for GlobalTheory.Proof.theta_zero_one_lower_vanish.inv_mul_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:05:42.588364+00:00
-- url     : https://prove2.me/submissions/28977bf8-5de5-4c9e-ba9c-f09c2a580391

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_ab.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaZeroOneLowerVanish
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.theta_zero_one_lower_vanish
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {n : ℕ}
namespace GlobalTheory.Proof.theta_zero_one_lower_vanish
theorem _root_.solution (A e : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det)
    (hmem : ∀ i, (fun a => e a i) ∈ Submodule.span ℂ {v : Fin n → ℂ | ∃ j ≤ i, v = fun a => A a j}) :
    (A⁻¹ * e).BlockTriangular id := by
  intro a i h
  have hle : Submodule.span ℂ {v : Fin n → ℂ | ∃ j ≤ i, v = fun a => A a j} ≤
      (lowerZero n i).comap (A⁻¹).mulVecLin := by
    rw [Submodule.span_le]
    rintro v ⟨j, hj, rfl⟩ b hb
    have h1 : (A⁻¹ * A) b j = (1 : Matrix (Fin n) (Fin n) ℂ) b j := by
      rw [nonsing_inv_mul _ hA]
    rw [mul_apply] at h1
    simp only [Matrix.mulVecLin_apply, mulVec, dotProduct]
    rw [h1, one_apply_ne]
    exact fun e' => absurd (e' ▸ hb) (not_lt.2 hj)
  have := hle (hmem i) a h
  simpa [Matrix.mulVecLin_apply, mulVec, dotProduct, mul_apply] using this
end GlobalTheory.Proof.theta_zero_one_lower_vanish
