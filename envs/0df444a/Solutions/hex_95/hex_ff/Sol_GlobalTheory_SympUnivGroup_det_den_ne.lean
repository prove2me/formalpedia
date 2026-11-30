-- Prove2me | solution 1 for GlobalTheory.SympUnivGroup.det_den_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:29.970694+00:00
-- url     : https://prove2.me/submissions/9bda2337-f5d9-40da-8c60-3fac2dcf9e4d

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreLast
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealAdd
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherAlt
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealOne
import Definitions.hex_cb.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction
import Theorems.hex_db.hex_2f.Thm_GlobalTheory_SympUnivGroup_cx_transpose
import Theorems.hex_c5.hex_70.Thm_GlobalTheory_SympUnivGroup_cx_conjTranspose
import Theorems.hex_cc.hex_f1.Thm_GlobalTheory_SympUnivGroup_den_eq
import Theorems.hex_8d.hex_9c.Thm_GlobalTheory_SympUnivGroup_rels
import Theorems.hex_25.hex_84.Thm_GlobalTheory_SympUnivGroup_skew
import Theorems.hex_2c.hex_55.Thm_GlobalTheory_SympUnivGroup_eq_zero_of_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.SympUnivGroup
variable {g : ℕ}
namespace GlobalTheory.SympUnivGroup
theorem _root_.solution (γ : Sp g) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) :
    (den γ τ).det ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := rels γ
  intro h0
  obtain ⟨v, hv, hq⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hs := skew h1 h2 h3 τᴴ τ
  have hD : (den γ τ)ᴴ = τᴴ * (cx γ.mat.toBlocks₂₁)ᵀ + (cx γ.mat.toBlocks₂₂)ᵀ := by
    rw [den_eq, conjTranspose_add, conjTranspose_mul, cx_conjTranspose, cx_conjTranspose,
      cx_transpose, cx_transpose]
  have hN : (cx γ.mat.toBlocks₁₁ * τ + cx γ.mat.toBlocks₁₂)ᴴ =
      τᴴ * (cx γ.mat.toBlocks₁₁)ᵀ + (cx γ.mat.toBlocks₁₂)ᵀ := by
    rw [conjTranspose_add, conjTranspose_mul, cx_conjTranspose, cx_conjTranspose,
      cx_transpose, cx_transpose]
  rw [← hD, ← hN, ← den_eq] at hs
  have hz : star v ⬝ᵥ ((τ - τᴴ) *ᵥ v) = 0 := by
    rw [← hs, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hq, mulVec_zero, sub_zero,
      dotProduct_mulVec, ← star_mulVec, hq]
    simp
  have hY : τ - τᴴ = (2 * Complex.I) • cx (τ.map Complex.im) := by
    ext i j
    have hij : τ j i = τ i j := by simpa using congrFun (congrFun hτ.1 i) j
    simp only [Matrix.sub_apply, conjTranspose_apply, hij, Matrix.smul_apply, cx, map_apply, smul_eq_mul]
    apply Complex.ext <;> simp [hij] <;> ring
  rw [hY, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at hz
  rcases hz with hz | hz
  · norm_num [Complex.ext_iff] at hz
  · exact hv (eq_zero_of_form hτ.2 hz)
end GlobalTheory.SympUnivGroup
