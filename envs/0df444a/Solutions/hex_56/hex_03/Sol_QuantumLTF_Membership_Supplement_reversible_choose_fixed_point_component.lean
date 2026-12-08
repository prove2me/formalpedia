-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.reversible_choose_fixed_point_component
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T19:28:13.97755+00:00
-- url     : https://prove2.me/submissions/5ecdba58-76ee-4bfe-a460-b884956e148b

import Theorems.hex_09.hex_d2.Thm_QuantumLTF_Membership_Supplement_tomography_squared_norm_comparator
import Theorems.hex_ea.hex_ff.Thm_QuantumLTF_Membership_Supplement_reversible_component_select_copy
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

private theorem offset_binary_norm_comparison (n a f : ℕ) (u v : Fin n → Qubits (a+1)) :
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



open QuantumLTF.Membership.Supplement Thm49Primitives

private theorem component_sequential {m : ℕ} (a c : Circuit gatesRev m)
    (v : EuclideanSpace ℂ (Qubits m)) :
    act (Circuit.unitary (a ++ c)) v = act c.unitary (act a.unitary v) := by
  simp only [Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]
  simp [act, Matrix.mulVec_mulVec]

theorem solution {m n a : ℕ} (f : ℕ)
    (u v : Fin n → Fin (a+1) → Fin m) (one temp : Fin m)
    (p : Fin (2*a+n+2) ↪ Fin m) (anc : Fin (2*a+n+3) ↪ Fin m)
    (dst : Fin (n*(a+1)) ↪ Fin m)
    (hpa : ∀ i j, p i ≠ anc j) (htp : temp ∉ Set.range p) (hta : ∀ j, temp ≠ anc j)
    (hot : one ≠ temp) (hop : one ∉ Set.range p)
    (hut : ∀ i j, u i j ≠ temp) (hvt : ∀ i j, v i j ≠ temp)
    (hup : ∀ i j, u i j ∉ Set.range p) (hvp : ∀ i j, v i j ∉ Set.range p)
    (hpd : ∀ i, dst i ∉ Set.range p)
    (hud : ∀ i j k, u i j ≠ dst k) (hvd : ∀ i j k, v i j ≠ dst k) :
    ∃ C : Circuit gatesRev m,
      C.size ≤ 2*(16*(2*a+n+2)+6)*(n*(a+2)*(a+2)) + 3*(n*(a+1)) ∧
      ∀ z : Qubits m, z one = true → z temp = false →
        (∀ j, z (anc j) = false) → (∀ j, z (p j) = false) → (∀ j, z (dst j) = false) →
        let U : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => fpVal (a+1) f (z ∘ u i))
        let V : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => fpVal (a+1) f (z ∘ v i))
        ∃ z' : Qubits m, act C.unitary (ket z) = ket z' ∧
          (∀ j, j ∉ Set.range p → j ∉ Set.range dst → z' j = z j) ∧
          (WithLp.toLp 2 (fun i => fpVal (a+1) f (fun k => z' (dst (finProdFinEquiv (i,k))))) :
            EuclideanSpace ℝ (Fin n)) = if ‖U‖ < ‖V‖ then V else U := by
  let c : Fin (a+2) → ℤ := Fin.snoc (fun j : Fin (a+1) => (2:ℤ)^(a-j.val)) (-(2:ℤ)^a)
  let extU (i : Fin n) : Fin (a+2) → Fin m := Fin.snoc (u i) one
  let extV (i : Fin n) : Fin (a+2) → Fin m := Fin.snoc (v i) one
  let flag := p (Fin.last (2*a+n+1))
  let uf (k : Fin (n*(a+1))) := u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let vf (k : Fin (n*(a+1))) := v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have E {P : Fin m → Prop} (d : Fin n → Fin (a+1) → Fin m)
      (h : ∀ i j, P (d i j)) (ho : P one) (i : Fin n) (k : Fin (a+2)) :
      P (Fin.snoc (α := fun _ => Fin m) (d i) one k) :=
    Fin.lastCases (motive := fun j => P (Fin.snoc (α := fun _ => Fin m) (d i) one j))
      (by simpa using ho) (fun j => by simpa using h i j) k
  obtain ⟨cmp,hcmp,cmpAct⟩ := tomography_squared_norm_comparator c extU extV p anc temp
    hpa htp hta (E (P := fun i => i ≠ temp) u hut hot) (E (P := fun i => i ≠ temp) v hvt hot)
    (E (P := fun i => i ∉ Set.range p) u hup hop) (E (P := fun i => i ∉ Set.range p) v hvp hop)
  obtain ⟨copy,hcopy,copyAct⟩ := reversible_component_select_copy flag uf vf dst
    (fun i hi => hpd i ⟨_,hi⟩) (fun i j => hud _ _ _) (fun i j => hvd _ _ _)
  refine ⟨cmp++copy, ?_, ?_⟩
  · simp only [Circuit.size,List.length_append]
    exact Nat.add_le_add hcmp hcopy
  intro z hone htemp hanc hp hd U V
  have H (g : Fin (a+1) → Fin m) : z ∘ Fin.snoc g one = Fin.snoc (z ∘ g) true := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [Function.comp_def,hone]
    · simp [Function.comp_def]
  obtain ⟨hNorm,hlo,hhi⟩ := offset_binary_norm_comparison n a f (fun i => z ∘ u i) (fun i => z ∘ v i)
  obtain ⟨z₁,hz₁,hkeep₁,hflag⟩ := cmpAct z htemp hanc hp
    (by simpa only [extU,extV,H] using hlo) (by simpa only [extU,extV,H] using hhi)
  obtain ⟨z₂,hz₂,hkeep₂,hbits⟩ := copyAct z₁
  refine ⟨z₂, by rw [component_sequential,hz₁,hz₂],
    fun j hjp hjd => (hkeep₂ j hjd).trans (hkeep₁ j hjp),?_⟩
  have Hflag : z₁ flag = decide (‖U‖ < ‖V‖) := by
    change ((∑ i, section5_integer_bit_value c (Fin.snoc (z ∘ u i) true)^2) <
      ∑ i, section5_integer_bit_value c (Fin.snoc (z ∘ v i) true)^2) ↔ ‖U‖ < ‖V‖ at hNorm
    simpa only [flag,extU,extV,H,hNorm] using hflag
  have Hout (i : Fin n) (j : Fin (a+1)) :
      z₂ (dst (finProdFinEquiv (i,j))) =
        if ‖U‖ < ‖V‖ then z (v i j) else z (u i j) := by
    have H' := hbits (finProdFinEquiv (i,j))
    have HB := hkeep₁ _ (hpd (finProdFinEquiv (i,j)))
    simp only [uf,vf,Equiv.symm_apply_apply,Hflag,hkeep₁ _ (hup i j),hkeep₁ _ (hvp i j),
      HB,hd] at H'
    simpa only [Bool.false_xor,decide_eq_true_eq] using H'
  split_ifs with h
  · have hwords (i : Fin n) : (fun k => z₂ (dst (finProdFinEquiv (i,k)))) = z ∘ v i :=
      funext (fun j => by simpa [h] using Hout i j)
    simp only [V,hwords]
  · have hwords (i : Fin n) : (fun k => z₂ (dst (finProdFinEquiv (i,k)))) = z ∘ u i :=
      funext (fun j => by simpa [h] using Hout i j)
    simp only [U,hwords]
