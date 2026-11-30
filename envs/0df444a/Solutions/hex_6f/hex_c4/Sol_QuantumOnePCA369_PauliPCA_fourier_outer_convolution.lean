-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.fourier_outer_convolution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:31:57.743769+00:00
-- url     : https://prove2.me/submissions/7df6b222-a819-42f9-87e8-4db8d2994029

import Mathlib
open Matrix
namespace QuantumOnePCA369.PauliPCA.FCaux
theorem sgn_add (a b : ZMod 2) :
    ((-1 : ℂ) ^ (a + b).val) = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]
theorem sgn_star (a : ZMod 2) : star ((-1 : ℂ) ^ a.val) = (-1 : ℂ) ^ a.val := by
  simp [star_pow]
theorem conv_identity {n k : ℕ} (f g : (Fin n → ZMod 2) → Fin k → ℂ) (x : Fin n → ZMod 2) :
    (Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ z, ((-1 : ℂ) ^ (x ⬝ᵥ z).val) •
        ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, vecMulVec (f y) (star (g (z + y)))) =
      vecMulVec ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, ((-1 : ℂ) ^ (x ⬝ᵥ y).val) • f y)
        (star ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ •
          ∑ w, ((-1 : ℂ) ^ (x ⬝ᵥ w).val) • g w)) := by
  set c : ℂ := (Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹
  have hc : star c = c := by simp [c]
  set s : (Fin n → ZMod 2) → ℂ := fun z => (-1 : ℂ) ^ (x ⬝ᵥ z).val
  have hs : ∀ z y, s (z + y) = s z * s y := fun z y => by
    simp only [s, dotProduct_add, sgn_add]
  have hss : ∀ z, star (s z) = s z := fun z => sgn_star _
  have hsq : ∀ y, s y * s y = 1 := fun y => by
    simp only [s]; rw [← mul_pow]; norm_num
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul, Pi.star_apply,
    star_smul, star_sum, Finset.sum_apply, Pi.smul_apply, hc]
  have key : ∀ y, ∑ z, s z * star (g (z + y) j) = s y * ∑ w, s w * star (g w j) := by
    intro y
    have hyy : y + y = 0 := by
      funext t; simp only [Pi.add_apply, Pi.zero_apply]
      generalize y t = a; fin_cases a <;> rfl
    rw [Fintype.sum_equiv (Equiv.addRight y) (fun z => s z * star (g (z + y) j))
      (fun w => s (w + y) * star (g w j)) (fun z => by
        simp only [Equiv.coe_addRight, add_assoc, hyy, add_zero])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hs]; ring
  calc c * ∑ z, s z * (c * ∑ y, f y i * star (g (z + y) j))
      = c * c * ∑ y, f y i * ∑ z, s z * star (g (z + y) j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        ring
    _ = c * c * ∑ y, f y i * (s y * ∑ w, s w * star (g w j)) := by simp only [key]
    _ = c * c * ((∑ y, s y * f y i) * ∑ w, s w * star (g w j)) := by
        rw [Finset.sum_mul]; congr 1
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = (c * ∑ y, s y * f y i) * (c * ∑ w, s w * star (g w j)) := by ring
    _ = _ := by simp only [s, sgn_star]
end QuantumOnePCA369.PauliPCA.FCaux
open Matrix in
theorem solution :
    ∀ {n k : ℕ} (f g : (Fin n → ZMod 2) → Fin k → ℂ) (x : Fin n → ZMod 2), (Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ z, ((-1 : ℂ) ^ (x ⬝ᵥ z).val) • ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, vecMulVec (f y) (star (g (z + y)))) = vecMulVec ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, ((-1 : ℂ) ^ (x ⬝ᵥ y).val) • f y) (star ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ w, ((-1 : ℂ) ^ (x ⬝ᵥ w).val) • g w)) := by
  intro n k f g x
  exact QuantumOnePCA369.PauliPCA.FCaux.conv_identity f g x
