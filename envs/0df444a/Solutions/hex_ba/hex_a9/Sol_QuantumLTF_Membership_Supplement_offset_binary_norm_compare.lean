-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.offset_binary_norm_compare
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T19:22:34.751476+00:00
-- url     : https://prove2.me/submissions/2b2d635a-63df-4796-ad4b-3d5582ba0df1

import Mathlib
import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal
import Definitions.hex_69.hex_3a.Def_Section5Verified_Section5SignedDotCircuit

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership

private theorem offset_coefficients (a : ℕ) (u : Qubits (a+1)) :
    let c : Fin (a+2) → ℤ := Fin.snoc (fun j : Fin (a+1) => (2:ℤ)^(a-j.val)) (-(2:ℤ)^a)
    section5_integer_bit_value c (Fin.snoc u true) = (bitsToNat u:ℤ)-(2:ℤ)^a := by
  intro c
  rw [section5_integer_bit_value, Fin.sum_univ_castSucc, bitsToNat, Nat.cast_sum]
  simp only [c,Fin.snoc_last,Fin.snoc_castSucc,Bool.true_eq,if_true,sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases u i <;> simp

theorem solution (n a f : ℕ) (u v : Fin n → Qubits (a+1)) :
    let c : Fin (a+2) → ℤ := Fin.snoc (fun j : Fin (a+1) => (2:ℤ)^(a-j.val)) (-(2:ℤ)^a)
    let L := ∑ i, section5_integer_bit_value c (Fin.snoc (u i) true)^2
    let R := ∑ i, section5_integer_bit_value c (Fin.snoc (v i) true)^2
    let U : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => fpVal (a+1) f (u i))
    let V : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => fpVal (a+1) f (v i))
    (L < R ↔ ‖U‖ < ‖V‖) ∧ (-(2:ℤ)^(2*a+n+1) ≤ L-R ∧ L-R < (2:ℤ)^(2*a+n+1)) := by
  intro c L R U V
  have term_bound (w : Qubits (a+1)) :
      0 ≤ section5_integer_bit_value c (Fin.snoc w true)^2 ∧
        section5_integer_bit_value c (Fin.snoc w true)^2 ≤ (2:ℤ)^(2*a) := by
    refine ⟨sq_nonneg _,?_⟩
    have H := (bitsEquivFin _ w).isLt
    rw [bitsEquivFin_apply] at H
    have H' : (bitsToNat w:ℤ) < (2:ℤ)^(a+1) := by exact_mod_cast H
    have h₀ : 0 ≤ (bitsToNat w:ℤ) := by positivity
    rw [offset_coefficients a w, mul_comm 2 a, pow_mul]
    rw [pow_succ] at H'
    exact sq_le_sq' (by linarith) (by linarith)
  have bound (w : Fin n → Qubits (a+1)) :
      let S := ∑ i, section5_integer_bit_value c (Fin.snoc (w i) true)^2
      0 ≤ S ∧ S ≤ (n:ℤ)*(2:ℤ)^(2*a) := by
    intro S
    refine ⟨Finset.sum_nonneg fun i _ => (term_bound (w i)).1,?_⟩
    calc
      S ≤ ∑ _ : Fin n, (2:ℤ)^(2*a) := Finset.sum_le_sum fun i _ => (term_bound (w i)).2
      _ = _ := by simp
  have hscale (w : Fin n → Qubits (a+1)) :
      ‖(WithLp.toLp 2 (fun i => fpVal (a+1) f (w i)) : EuclideanSpace ℝ (Fin n))‖^2 =
        ((∑ i, section5_integer_bit_value c (Fin.snoc (w i) true)^2 : ℤ):ℝ) /
          ((2:ℝ)^f)^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Int.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [offset_coefficients a (w i)]
    simp only [Real.norm_eq_abs,sq_abs,fpVal,pow_succ (2:ℝ) a]
    push_cast
    rw [div_pow]
    ring
  refine ⟨?_,?_⟩
  · have HL : ‖U‖^2 = (L:ℝ) / ((2:ℝ)^f)^2 := hscale u
    have HR : ‖V‖^2 = (R:ℝ) / ((2:ℝ)^f)^2 := hscale v
    rw [← Int.cast_lt (R := ℝ)]
    rw [← div_lt_div_iff_of_pos_right (show 0 < ((2:ℝ)^f)^2 by positivity),← HL,← HR]
    exact sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)
  · have hint : (n:ℤ) < (2:ℤ)^(n+1) := by
      exact_mod_cast (show n < 2^(n+1) from (Nat.lt_two_pow_self (n := n+1)).trans' (Nat.lt_succ_self _))
    have HH : (n:ℤ)*(2:ℤ)^(2*a) < (2:ℤ)^(2*a+n+1) := by
      rw [show 2*a+n+1 = (n+1)+(2*a) by omega,pow_add]
      exact mul_lt_mul_of_pos_right hint (by positivity)
    have hL : 0 ≤ L ∧ L ≤ (n:ℤ)*(2:ℤ)^(2*a) := bound u
    have hR : 0 ≤ R ∧ R ≤ (n:ℤ)*(2:ℤ)^(2*a) := bound v
    omega
