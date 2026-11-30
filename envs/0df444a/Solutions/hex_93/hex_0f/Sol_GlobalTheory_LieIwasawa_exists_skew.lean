-- Prove2me | solution 1 for GlobalTheory.LieIwasawa.exists_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:09:02.78981+00:00
-- url     : https://prove2.me/submissions/266d2e15-f005-453b-845a-7006678910ee

import Mathlib
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraVectorDecomposition
import Theorems.hex_bd.hex_89.Thm_GlobalTheory_LieIwasawa_star_sd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.LieIwasawa
variable {n : ℕ}
namespace GlobalTheory.LieIwasawa
theorem _root_.solution (D : Matrix (Fin n) (Fin n) ℂ) (hD : Dᴴ = D) (s : ℂ) (hs : star s = s)
    (u x : Fin n → ℂ) (hu : D *ᵥ u = s • u) (hx : D *ᵥ x = s • x) (hr : star x ⬝ᵥ x ≠ 0)
    (him : star x ⬝ᵥ u + star u ⬝ᵥ x = 0) :
    ∃ Z : Matrix (Fin n) (Fin n) ℂ, Zᴴ = -Z ∧ D * Z = Z * D ∧ Z *ᵥ x = u ∧
      ∀ y, star x ⬝ᵥ y = 0 → star u ⬝ᵥ y = 0 → Z *ᵥ y = 0 := by
  set r := star x ⬝ᵥ x with hrdef
  set q := star u ⬝ᵥ x with hq
  have hrs : star r = r := by
    rw [hrdef, star_sd]
  have hqs : star q = -q := by
    have : star q = star x ⬝ᵥ u := by rw [hq, star_sd]
    rw [this]; linear_combination him
  have hu' : star u ᵥ* D = s • star u := by
    have := congrArg star hu
    rw [Matrix.star_mulVec, hD, star_smul, hs] at this
    exact this
  have hx' : star x ᵥ* D = s • star x := by
    have := congrArg star hx
    rw [Matrix.star_mulVec, hD, star_smul, hs] at this
    exact this
  have hmv : ∀ a b y : Fin n → ℂ, Matrix.vecMulVec a b *ᵥ y = (b ⬝ᵥ y) • a := by
    intro a b y
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨r⁻¹ • (Matrix.vecMulVec u (star x) - Matrix.vecMulVec x (star u)) +
    (q / r ^ 2) • Matrix.vecMulVec x (star x), ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_vecMulVec, star_star, star_inv₀, star_div₀, star_pow, hrs, hqs]
    module
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hu, hx, hu', hx',
      Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]
  · simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, hmv, ← hrdef, ← hq]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  · intro y h1 h2
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, hmv, h1, h2]
end GlobalTheory.LieIwasawa
