-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pauli_trace_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:51:07.688137+00:00
-- url     : https://prove2.me/submissions/e917cd7f-e1e3-4c3d-8a61-44f8d0ee521d

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_f8.hex_99.Thm_QuantumOnePCA369_PauliPCA_pauli_basis_action
open Matrix
namespace QuantumOnePCA369.PauliPCA.HOaux
open QuantumOnePCA369.PauliPCA
lemma bits_add_self {n : ℕ} (x : Bits n) : x + x = 0 := by
  funext i; exact CharTwo.add_self_eq_zero (x i)
lemma I_pow_mod (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
lemma iPow_add (a b : ZMod 4) : iPow (a + b) = iPow a * iPow b := by
  unfold iPow
  rw [ZMod.val_add, I_pow_mod, pow_add]
lemma iPow_zero : iPow 0 = 1 := by simp [iPow]
lemma iPow_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    iPow (∑ i ∈ s, f i) = ∏ i ∈ s, iPow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iPow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, iPow_add, ih]
theorem sgn_add' (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
    simp [sgn, h11, show (1 : ZMod 2).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl]
theorem prod_sgn {ι : Type*} (S : Finset ι) (c : ι → ZMod 2) :
    ∏ j ∈ S, sgn (c j) = sgn (∑ j ∈ S, c j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sgn, show (0 : ZMod 2).val = 0 from rfl]
  | insert j S hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, sgn_add']
lemma iPow_mul_neg (a : ZMod 4) : iPow a * iPow (-a) = 1 := by
  rw [← iPow_add, add_neg_cancel]; simp [iPow]
lemma star_iPow (a : ZMod 4) : star (iPow a) = iPow (-a) := by
  have h1 : iPow a * star (iPow a) = 1 := by
    have : ‖iPow a‖ = 1 := by simp [iPow]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, this]; simp
  have h2 := iPow_mul_neg a
  have hne : iPow a ≠ 0 := by intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)
lemma star_sgn (b : ZMod 2) : star (sgn b) = sgn b := by
  simp [sgn]
lemma two_bit2 (a b : ZMod 2) :
    iPow (2 * ((a.val : ZMod 4) * (b.val : ZMod 4))) = sgn (a * b) := by
  have hv : (2 * ((a.val : ZMod 4) * (b.val : ZMod 4))).val = 2 * (a * b).val := by
    revert a b; decide
  unfold iPow sgn
  rw [hv, pow_mul, Complex.I_sq]
lemma iPow_two_dot4 {n : ℕ} (x z : Bits n) : iPow (2 * dot4 x z) = sgn (dot2 x z) := by
  unfold dot4 dot2
  rw [Finset.mul_sum, iPow_sum, ← prod_sgn]
  exact Finset.prod_congr rfl fun j _ => two_bit2 _ _
lemma sgn_mul_self (b : ZMod 2) : sgn b * sgn b = 1 := by
  rw [← sgn_add', CharTwo.add_self_eq_zero]; simp [sgn]
lemma dot2_comm {n : ℕ} (x z : Bits n) : dot2 z x = dot2 x z := by
  unfold dot2; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
lemma dot2_add {n : ℕ} (z a b : Bits n) : dot2 z (a + b) = dot2 z a + dot2 z b := by
  unfold dot2; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by
    simp [Pi.add_apply, mul_add]
lemma pauli_entry {n : ℕ} (x z a b : Bits n) :
    pauli x z a b = if a = b + x then iPow (dot4 x z) * sgn (dot2 z b) else 0 := by
  have h := congrFun (pauli_basis_action x z b) a
  have hcol : (pauli x z *ᵥ Pi.single b (1 : ℂ)) a = pauli x z a b := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [hcol] at h
  rw [h]
  simp [Pi.single_apply]
lemma mul_entry {n : ℕ} (x z x' z' a b : Bits n) :
    (pauli x z * pauli x' z') a b =
      if a = b + x' + x then iPow (dot4 x z) * sgn (dot2 z (b + x')) * (iPow (dot4 x' z') * sgn (dot2 z' b))
      else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (b + x')]
  · rw [pauli_entry, pauli_entry x' z' (b + x') b, if_pos rfl]
    split_ifs <;> simp
  · intro m _ hm
    rw [pauli_entry x' z' m b, if_neg hm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
theorem sgn_add_pow (a b : ZMod 2) :
    ((-1 : ℂ) ^ (a + b).val) = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]
theorem sgn_sum {ι : Type*} (S : Finset ι) (c : ι → ZMod 2) :
    (-1 : ℂ) ^ (∑ j ∈ S, c j).val = ∏ j ∈ S, (-1 : ℂ) ^ (c j).val := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, sgn_add_pow, ih]
theorem char_sum_one (a : ZMod 2) :
    ∑ b : ZMod 2, (-1 : ℂ) ^ (a * b).val = if a = 0 then 2 else 0 := by
  have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hsum : ∀ f : ZMod 2 → ℂ, ∑ w : ZMod 2, f w = f 0 + f 1 := fun f => Fin.sum_univ_two f
  rw [hsum]
  rcases h2 a with rfl | rfl
  · simp; norm_num
  · simp [show (1 : ZMod 2).val = 1 from rfl, show (1 : ZMod 2) ≠ 0 by decide]
theorem char_sum {n : ℕ} (w : Fin n → ZMod 2) :
    ∑ z : Fin n → ZMod 2, (-1 : ℂ) ^ (w ⬝ᵥ z).val =
      if w = 0 then (Fintype.card (Fin n → ZMod 2) : ℂ) else 0 := by
  have h1 : ∀ z : Fin n → ZMod 2, (-1 : ℂ) ^ (w ⬝ᵥ z).val = ∏ j, (-1 : ℂ) ^ (w j * z j).val := by
    intro z; rw [dotProduct, sgn_sum]
  simp only [h1]
  have h3 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (ZMod 2)))
    (fun j b => (-1 : ℂ) ^ (w j * b).val)
  rw [Fintype.piFinset_univ] at h3
  rw [← h3]
  simp only [char_sum_one]
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases hw : w = 0
  · subst hw; simp [ZMod.card]
  · have : ¬ ∀ i, w i = 0 := fun h => hw (funext h)
    simp [this, hw]
theorem trace_orth {n : ℕ} (x z x' z' : Bits n) :
    (pauli x z * pauli x' z').trace = if x = x' ∧ z = z' then (2 : ℂ) ^ n else 0 := by
  have hxx : ∀ u : Bits n, u + u = 0 := bits_add_self
  rw [Matrix.trace]
  simp only [Matrix.diag, mul_entry]
  by_cases hx : x = x'
  · subst hx
    have hP : ∀ b : Bits n, iPow (dot4 x z) * sgn (dot2 z (b + x)) * (iPow (dot4 x z') * sgn (dot2 z' b)) =
        iPow (dot4 x z) * iPow (dot4 x z') * sgn (dot2 z x) * (-1 : ℂ) ^ ((z + z') ⬝ᵥ b).val := by
      intro b
      have : (-1 : ℂ) ^ ((z + z') ⬝ᵥ b).val = sgn (dot2 z b) * sgn (dot2 z' b) := by
        rw [add_dotProduct, sgn_add_pow]; rfl
      rw [this, dot2_add, sgn_add']; ring
    rw [Finset.sum_congr rfl (fun b _ => by rw [if_pos (by rw [add_assoc, hxx, add_zero]), hP b])]
    rw [← Finset.mul_sum, char_sum]
    have hz : z + z' = 0 ↔ z = z' := by
      constructor
      · intro h; have := congrArg (· + z') h; simpa [add_assoc, hxx] using this
      · rintro rfl; exact hxx z
    by_cases hzz : z = z'
    · subst hzz
      rw [if_pos (hxx z), if_pos ⟨rfl, rfl⟩]
      have hsq : iPow (dot4 x z) * iPow (dot4 x z) = sgn (dot2 x z) := by
        rw [← iPow_add, ← two_mul, iPow_two_dot4]
      rw [hsq, dot2_comm, sgn_mul_self, one_mul]
      simp [ZMod.card]
    · rw [if_neg (fun h => hzz (hz.1 h)), if_neg (fun h => hzz h.2), mul_zero]
  · rw [if_neg (fun h => hx h.1)]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    intro h
    apply hx
    have : b + (x' + x) = b + 0 := by rw [← add_assoc, ← h, add_zero]
    have h2 := add_left_cancel this
    have := congrArg (· + x) h2
    simpa [add_assoc, hxx] using this.symm
end QuantumOnePCA369.PauliPCA.HOaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n : ℕ} (x z x' z' : Bits n), (pauli x z * pauli x' z').trace = if x = x' ∧ z = z' then (2 : ℂ) ^ n else 0 := by
  intro n x z x1 z1
  exact QuantumOnePCA369.PauliPCA.HOaux.trace_orth x z x1 z1
