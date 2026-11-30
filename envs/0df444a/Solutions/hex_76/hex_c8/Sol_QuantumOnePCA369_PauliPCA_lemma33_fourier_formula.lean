-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lemma33_fourier_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:22:26.230695+00:00
-- url     : https://prove2.me/submissions/f92e3f54-1d6b-4b96-b414-bc9066ebb64e

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_6f.hex_c4.Thm_QuantumOnePCA369_PauliPCA_fourier_outer_convolution
import Theorems.hex_2b.hex_0e.Thm_QuantumOnePCA369_PauliPCA_walsh_fourier_inversion
import Theorems.hex_20.hex_37.Thm_QuantumOnePCA369_PauliPCA_projected_affine_pauli_convolution
open Matrix
namespace QuantumOnePCA369.PauliPCA.FWaux
open QuantumOnePCA369.PauliPCA
theorem inversion_matrix {n k : ℕ} (C : (Fin n → ZMod 2) → Matrix (Fin k) (Fin k) ℂ)
    (x : Fin n → ZMod 2) :
    ∑ z, ((-1 : ℂ) ^ (x ⬝ᵥ z).val) •
        ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, ((-1 : ℂ) ^ (z ⬝ᵥ y).val) • C y) = C x := by
  ext a b
  have h := congrFun (walsh_fourier_inversion (fun y i => C y i b) x) a
  simpa [Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, Pi.smul_apply] using h
theorem lemma33_fourier {n k : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : A.IsSymm)
    (c x : Bits n) (U : Matrix (Bits n) (Fin k) ℂ) :
    Uᴴ * pauli x (A *ᵥ x + c) * U =
      (iPow (dot4 x (A *ᵥ x + c) - quad4 A x) * (Fintype.card (Fin n → ZMod 2) : ℂ)) •
        ∑ z, ((-1 : ℂ) ^ (x ⬝ᵥ z).val) •
          vecMulVec ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, ((-1 : ℂ) ^ (z ⬝ᵥ y).val) •
              (iPow (quad4 A y) • (Uᴴ *ᵥ Pi.single y 1)))
            (star ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ w, ((-1 : ℂ) ^ (z ⬝ᵥ w).val) •
              ((iPow (quad4 A w) * sgn (dot2 w c)) • (Uᴴ *ᵥ Pi.single w 1)))) := by
  set u : Bits n → Fin k → ℂ := fun y => iPow (quad4 A y) • (Uᴴ *ᵥ Pi.single y 1)
  set v : Bits n → Fin k → ℂ := fun y => (iPow (quad4 A y) * sgn (dot2 y c)) • (Uᴴ *ᵥ Pi.single y 1)
  set N : ℂ := (Fintype.card (Fin n → ZMod 2) : ℂ)
  have hN : N ≠ 0 := by simp [N, ZMod.card]
  set Cv : (Fin n → ZMod 2) → Matrix (Fin k) (Fin k) ℂ :=
    fun z => N⁻¹ • ∑ y, vecMulVec (u y) (star (v (z + y)))
  have hconv : Uᴴ * pauli x (A *ᵥ x + c) * U =
      iPow (dot4 x (A *ᵥ x + c) - quad4 A x) • ∑ y, vecMulVec (u y) (star (v (x + y))) :=
    projected_affine_pauli_convolution A hA c x U
  have hFC : ∀ z, N⁻¹ • ∑ w, ((-1 : ℂ) ^ (z ⬝ᵥ w).val) • Cv w =
      vecMulVec (N⁻¹ • ∑ y, ((-1 : ℂ) ^ (z ⬝ᵥ y).val) • u y)
        (star (N⁻¹ • ∑ w, ((-1 : ℂ) ^ (z ⬝ᵥ w).val) • v w)) :=
    fun z => fourier_outer_convolution u v z
  have hinv := inversion_matrix Cv x
  have e1 : ∑ z, ((-1 : ℂ) ^ (x ⬝ᵥ z).val) •
      vecMulVec (N⁻¹ • ∑ y, ((-1 : ℂ) ^ (z ⬝ᵥ y).val) • u y)
        (star (N⁻¹ • ∑ w, ((-1 : ℂ) ^ (z ⬝ᵥ w).val) • v w)) = Cv x := by
    rw [← hinv]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hFC z]
  rw [hconv, e1]
  simp only [Cv, smul_smul]
  congr 1
  rw [mul_assoc, mul_inv_cancel₀ hN, mul_one]
end QuantumOnePCA369.PauliPCA.FWaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n k : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)), A.IsSymm → ∀ (c x : Bits n) (U : Matrix (Bits n) (Fin k) ℂ), Uᴴ * pauli x (A *ᵥ x + c) * U = (iPow (dot4 x (A *ᵥ x + c) - quad4 A x) * (Fintype.card (Fin n → ZMod 2) : ℂ)) • ∑ z, ((-1 : ℂ) ^ (x ⬝ᵥ z).val) • vecMulVec ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, ((-1 : ℂ) ^ (z ⬝ᵥ y).val) • (iPow (quad4 A y) • (Uᴴ *ᵥ Pi.single y 1))) (star ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ w, ((-1 : ℂ) ^ (z ⬝ᵥ w).val) • ((iPow (quad4 A w) * sgn (dot2 w c)) • (Uᴴ *ᵥ Pi.single w 1)))) := by
  intro n k A hA c x U
  exact QuantumOnePCA369.PauliPCA.FWaux.lemma33_fourier A hA c x U
