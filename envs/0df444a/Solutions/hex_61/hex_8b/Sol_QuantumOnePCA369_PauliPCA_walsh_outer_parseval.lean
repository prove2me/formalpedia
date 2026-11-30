-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.walsh_outer_parseval
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:17:14.76339+00:00
-- url     : https://prove2.me/submissions/f4a7e4fa-3b2f-4da4-bd76-5e137b2d7e90

import Mathlib
import Theorems.hex_2b.hex_0e.Thm_QuantumOnePCA369_PauliPCA_walsh_fourier_inversion
open Matrix
namespace QuantumOnePCA369.PauliPCA.WVaux
open QuantumOnePCA369.PauliPCA
lemma sign_star {n : ℕ} (x w : Fin n → ZMod 2) :
    star ((-1 : ℂ) ^ (x ⬝ᵥ w).val) = (-1 : ℂ) ^ (x ⬝ᵥ w).val := by
  rcases neg_one_pow_eq_or ℂ (x ⬝ᵥ w).val with h | h <;> rw [h] <;> simp
theorem parseval {n k : ℕ} (f g : (Fin n → ZMod 2) → Fin k → ℂ) :
    ∑ x, vecMulVec ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, ((-1 : ℂ) ^ (x ⬝ᵥ y).val) • f y)
        (star ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ w, ((-1 : ℂ) ^ (x ⬝ᵥ w).val) • g w)) =
      (Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, vecMulVec (f y) (star (g y)) := by
  set N : ℂ := (Fintype.card (Fin n → ZMod 2) : ℂ) with hN
  set fh : (Fin n → ZMod 2) → Fin k → ℂ := fun x => N⁻¹ • ∑ y, ((-1 : ℂ) ^ (x ⬝ᵥ y).val) • f y
    with hfh
  have hNr : star N⁻¹ = N⁻¹ := by simp [hN]
  ext i j
  simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
  have hg : ∀ x, star ((N⁻¹ • ∑ w, ((-1 : ℂ) ^ (x ⬝ᵥ w).val) • g w) j) =
      N⁻¹ * ∑ w, ((-1 : ℂ) ^ (x ⬝ᵥ w).val) * star (g w j) := by
    intro x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, star_mul', star_sum, sign_star, hNr]
  simp only [Pi.star_apply, hg]
  have hswap : ∑ x, fh x i * (N⁻¹ * ∑ w, ((-1 : ℂ) ^ (x ⬝ᵥ w).val) * star (g w j)) =
      N⁻¹ * ∑ w, (∑ x, ((-1 : ℂ) ^ (w ⬝ᵥ x).val) * fh x i) * star (g w j) := by
    calc ∑ x, fh x i * (N⁻¹ * ∑ w, ((-1 : ℂ) ^ (x ⬝ᵥ w).val) * star (g w j))
        = ∑ x, ∑ w, N⁻¹ * (((-1 : ℂ) ^ (w ⬝ᵥ x).val) * fh x i * star (g w j)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [dotProduct_comm]; ring
      _ = ∑ w, ∑ x, N⁻¹ * (((-1 : ℂ) ^ (w ⬝ᵥ x).val) * fh x i * star (g w j)) := Finset.sum_comm
      _ = N⁻¹ * ∑ w, (∑ x, ((-1 : ℂ) ^ (w ⬝ᵥ x).val) * fh x i) * star (g w j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
  have hinv : ∀ w, ∑ x, ((-1 : ℂ) ^ (w ⬝ᵥ x).val) * fh x i = f w i := by
    intro w
    have := congrFun (walsh_fourier_inversion f w) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    simp only [hfh, hN, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  show ∑ x, fh x i * (N⁻¹ * ∑ w, ((-1 : ℂ) ^ (x ⬝ᵥ w).val) * star (g w j)) = _
  rw [hswap]
  simp_rw [hinv]
end QuantumOnePCA369.PauliPCA.WVaux
open Matrix in
theorem solution :
    ∀ {n k : ℕ} (f g : (Fin n → ZMod 2) → Fin k → ℂ), ∑ x, vecMulVec ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, ((-1 : ℂ) ^ (x ⬝ᵥ y).val) • f y) (star ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ w, ((-1 : ℂ) ^ (x ⬝ᵥ w).val) • g w)) = (Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, vecMulVec (f y) (star (g y)) := by
  intro n k f g
  exact QuantumOnePCA369.PauliPCA.WVaux.parseval f g
