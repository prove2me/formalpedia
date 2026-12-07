-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_amplification_log_degree
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T11:40:45.565643+00:00
-- url     : https://prove2.me/submissions/e668aec3-b0cc-4dc0-8ee5-e4da4c6b22b0

import Mathlib
import Definitions.hex_d5.hex_1c.Def_QAlgorithms_Defs_Hamiltonian
import Theorems.hex_16.hex_f6.Thm_QuantumLTF_Membership_Supplement_qht_amplification_odd_polynomial

open Polynomial QAlgorithms QuantumLTF.Membership.Supplement
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {b : ℝ} (hb : 0 < b) (hb₁ : b < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      ∃ (m : ℕ) (p : ℝ[X]),
        ((2*m+1:ℕ):ℝ) ≤ C*Real.log (1/δ) ∧ p.natDegree = 2*m+1 ∧
        HasParity (p.map Complex.ofRealHom) (2*m+1) ∧
        (∀ x ∈ Set.Icc (-1:ℝ) 1, |p.eval x| ≤ 1) ∧
        ∀ x ∈ Set.Icc b 1, 1-p.eval x ≤ δ^2/2048 := by
  let r := (1-b^2)/(1-b^2/4)
  have HB : b^2 < 1 := by nlinarith
  have hr₀ : 0 < r := by dsimp [r]; exact div_pos (by linarith) (by linarith)
  have hr₁ : r < 1 := by
    unfold r
    rw [div_lt_one (show 0 < 1-b^2/4 by linarith)]
    nlinarith
  let α := -Real.log r
  have hα : 0 < α := neg_pos.mpr (Real.log_neg hr₀ hr₁)
  let A := Real.log (4096/b)
  let ℓ := Real.log 2
  have hℓ : 0 < ℓ := Real.log_pos (by norm_num)
  have hA : 0 < A := Real.log_pos ((one_lt_div hb).mpr (by linarith))
  let C := (2/α)*(A/ℓ+2)+3/ℓ
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro δ hδ hδ₁
  let L := Real.log (1/δ)
  have hL : ℓ ≤ L := Real.log_le_log (by norm_num) ((le_div_iff₀ hδ).mpr (by linarith))
  let n := (A+2*L)/α
  have hn : 0 ≤ n := by unfold n; have := hℓ.trans_le hL; positivity
  let m := ⌈n⌉₊
  obtain ⟨p,hp,hpar,hbd,ha⟩ := qht_amplification_odd_polynomial m
  refine ⟨m,p,?_,hp,hpar,hbd,?_⟩
  · have hm := Nat.ceil_lt_add_one hn
    have H₀ : 1 ≤ L/ℓ := (one_le_div hℓ).mpr hL
    have H₁ : A ≤ (A/ℓ)*L := by
      have H' := mul_le_mul_of_nonneg_left H₀ hA.le
      linarith only [show A*(L/ℓ) = A/ℓ*L by ring,H']
    have H₂ : 3 ≤ 3/ℓ*L := by
      have H' := mul_le_mul_of_nonneg_left H₀ (show (0:ℝ) ≤ 3 by norm_num)
      linarith only [show 3*(L/ℓ) = 3/ℓ*L by ring,H']
    have H₃ : (2/α)*(A+2*L) ≤ (2/α)*(A/ℓ*L+2*L) :=
      mul_le_mul_of_nonneg_left (add_le_add_left H₁ _) (by positivity)
    push_cast
    change 2*(m:ℝ)+1 ≤ C*L
    calc
      _ ≤ 2*(n+1)+1 := by change (m:ℝ) < n+1 at hm; linarith
      _ = (2/α)*(A+2*L)+3 := by unfold n; ring
      _ ≤ (2/α)*(A/ℓ*L+2*L)+3/ℓ*L := add_le_add H₃ H₂
      _ = _ := by unfold C; ring
  · intro x hx
    apply (ha hb hx.1 hx.2).trans
    have H := Nat.le_ceil n
    change n ≤ (m:ℝ) at H
    have H' : (A+2*L) ≤ (m:ℝ)*α := by
      apply (div_le_iff₀ hα).mp
      exact H
    have expH : r^m ≤ Real.exp (-(A+2*L)) := calc
      _ = Real.exp ((m:ℝ)*Real.log r) := by rw [Real.exp_nat_mul,Real.exp_log hr₀]
      _ ≤ _ := Real.exp_le_exp.mpr (by unfold α at H'; linarith)
    have hE : Real.exp (-(A+2*L)) = b/4096*δ^2 := by
      unfold A L
      rw [neg_add,Real.exp_add,Real.exp_neg,Real.exp_log (by positivity : 0 < 4096/b),
        show -(2*Real.log (1/δ)) = -((2:ℕ)*Real.log (1/δ)) by norm_num,
        Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by positivity : 0 < 1/δ)]
      field_simp [hδ.ne',hb.ne']
    rw [hE] at expH
    have hh := mul_le_mul_of_nonneg_left expH (show 0 ≤ 2/b by positivity)
    change 2/b*r^m ≤ _
    calc
      _ ≤ (2/b)*(b/4096*δ^2) := hh
      _ = _ := by field_simp [hb.ne'] <;> ring
