-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.fwht_butterfly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:20:35.4783+00:00
-- url     : https://prove2.me/submissions/f98b6cbe-0e92-4250-9b35-e44ba875ba8d

import Mathlib
open Matrix
namespace QuantumOnePCA369.PauliPCA.FHaux
theorem sgn_add_pow (a b : ZMod 2) :
    ((-1 : ℂ) ^ (a + b).val) = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]
lemma cons_dot {n : ℕ} (b c : ZMod 2) (x y : Fin n → ZMod 2) :
    (Fin.cons b x : Fin (n + 1) → ZMod 2) ⬝ᵥ (Fin.cons c y : Fin (n + 1) → ZMod 2) = b * c + x ⬝ᵥ y := by
  simp [dotProduct, Fin.sum_univ_succ]
theorem fwht_step {n k : ℕ} (f : (Fin (n + 1) → ZMod 2) → Fin k → ℂ) (b : ZMod 2) (x : Fin n → ZMod 2) :
    (Fintype.card (Fin (n + 1) → ZMod 2) : ℂ)⁻¹ •
        ∑ w, ((-1 : ℂ) ^ ((Fin.cons b x : Fin (n + 1) → ZMod 2) ⬝ᵥ w).val) • f w =
      (1 / 2 : ℂ) • ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ •
          ∑ y, ((-1 : ℂ) ^ (x ⬝ᵥ y).val) • f (Fin.cons 0 y) +
        ((-1 : ℂ) ^ b.val) • ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ •
          ∑ y, ((-1 : ℂ) ^ (x ⬝ᵥ y).val) • f (Fin.cons 1 y))) := by
  have hM : (Fintype.card (Fin (n + 1) → ZMod 2) : ℂ) = 2 * (Fintype.card (Fin n → ZMod 2) : ℂ) := by
    simp [ZMod.card, pow_succ]; ring
  have hN : (Fintype.card (Fin n → ZMod 2) : ℂ) ≠ 0 := by simp [ZMod.card]
  have hsplit : ∑ w : Fin (n + 1) → ZMod 2, ((-1 : ℂ) ^ ((Fin.cons b x : Fin (n + 1) → ZMod 2) ⬝ᵥ w).val) • f w =
      ∑ y, ((-1 : ℂ) ^ (x ⬝ᵥ y).val) • f (Fin.cons 0 y) +
        ((-1 : ℂ) ^ b.val) • ∑ y, ((-1 : ℂ) ^ (x ⬝ᵥ y).val) • f (Fin.cons 1 y) := by
    rw [← (Fin.consEquiv fun _ => ZMod 2).sum_comp, Fintype.sum_prod_type]
    have h2 : ∀ g : ZMod 2 → Fin k → ℂ, ∑ c : ZMod 2, g c = g 0 + g 1 := fun g => Fin.sum_univ_two g
    rw [h2]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, cons_dot, mul_zero, mul_one, zero_add, sgn_add_pow,
      Finset.smul_sum, smul_smul]
  rw [hsplit, hM, smul_add, smul_smul, smul_add, smul_smul, smul_smul, smul_smul]
  congr 2
  · field_simp
  · field_simp
end QuantumOnePCA369.PauliPCA.FHaux
open Matrix in
theorem solution :
    ∀ {n k : ℕ} (f : (Fin (n + 1) → ZMod 2) → Fin k → ℂ) (b : ZMod 2) (x : Fin n → ZMod 2), (Fintype.card (Fin (n + 1) → ZMod 2) : ℂ)⁻¹ • ∑ w, ((-1 : ℂ) ^ ((Fin.cons b x : Fin (n + 1) → ZMod 2) ⬝ᵥ w).val) • f w = (1 / 2 : ℂ) • ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, ((-1 : ℂ) ^ (x ⬝ᵥ y).val) • f (Fin.cons 0 y) + ((-1 : ℂ) ^ b.val) • ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, ((-1 : ℂ) ^ (x ⬝ᵥ y).val) • f (Fin.cons 1 y))) := by
  intro n k f b x
  exact QuantumOnePCA369.PauliPCA.FHaux.fwht_step f b x
