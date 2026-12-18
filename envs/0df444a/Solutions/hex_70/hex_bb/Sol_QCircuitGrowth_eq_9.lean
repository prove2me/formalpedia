-- Prove2me | solution 1 for QCircuitGrowth.eq_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:08:24.552167+00:00
-- url     : https://prove2.me/submissions/5cbcea67-d0af-4815-9dbf-8e1bb0764c8b

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension
import Theorems.hex_2c.hex_ed.Thm_QCircuitGrowth_eq_7
import Theorems.hex_73.hex_e3.Thm_QCircuitGrowth_eq_8
import Theorems.hex_ea.hex_9e.Thm_QCircuitGrowth_sec3_dimB_monotone

open QCircuitGrowth
namespace P2M_EQ9

lemma dimSet_le_card {n : ℕ} (A : Set (MatN n)) :
    dimSet A ≤ ((Nat.card (Qubits n × Qubits n × Bool) : ℕ) : WithBot ℕ∞) := by
  unfold dimSet
  calc ringKrullDim (MvPolynomial (Qubits n × Qubits n × Bool) ℝ ⧸ vanishing A)
      ≤ ringKrullDim (MvPolynomial (Qubits n × Qubits n × Bool) ℝ) := ringKrullDim_quotient_le _
    _ = ringKrullDim ℝ + (Nat.card (Qubits n × Qubits n × Bool) : WithBot ℕ∞) :=
        MvPolynomial.ringKrullDim_of_isNoetherianRing
    _ = ((Nat.card (Qubits n × Qubits n × Bool) : ℕ) : WithBot ℕ∞) := by
        rw [ringKrullDim_eq_zero_of_field ℝ, zero_add]

lemma dimSet_nonneg {n : ℕ} (A : Set (MatN n)) (hA : A.Nonempty) : 0 ≤ dimSet A := by
  unfold dimSet
  obtain ⟨g, hg⟩ := hA
  have hne : vanishing A ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial (Qubits n × Qubits n × Bool) ℝ) ∈ vanishing A := by
      rw [h]; exact Submodule.mem_top
    unfold vanishing at h1
    rw [MvPolynomial.mem_vanishingIdeal_iff] at h1
    have := h1 (realCoord g) ⟨g, hg, rfl⟩
    simp at this
  haveI : Nontrivial (MvPolynomial (Qubits n × Qubits n × Bool) ℝ ⧸ vanishing A) :=
    Ideal.Quotient.nontrivial_iff.mpr hne
  exact ringKrullDim_nonneg_of_nontrivial

lemma dimSet_nat {n : ℕ} (A : Set (MatN n)) (hA : A.Nonempty) :
    ∃ d : ℕ, dimSet A = (d : WithBot ℕ∞) := by
  have h1 := dimSet_le_card A
  have h0 := dimSet_nonneg A hA
  generalize dimSet A = x at h1 h0 ⊢
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      exfalso
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ (((Nat.card (Qubits n × Qubits n × Bool) : ℕ) : ℕ∞) :
          WithBot ℕ∞) := h1
      rw [WithBot.coe_le_coe] at this
      exact absurd this (not_le.mpr (ENat.coe_lt_top _))
    | coe d => exact ⟨d, rfl⟩

lemma UB_nonempty {n : ℕ} (B : Architecture n) (k : ℕ) : (UB B k).Nonempty :=
  ⟨F B k (fun _ => 1), ⟨fun _ => 1, rfl⟩⟩

lemma dimB_nat {n : ℕ} (B : Architecture n) (k : ℕ) : ∃ d : ℕ, dimB B k = (d : WithBot ℕ∞) :=
  dimSet_nat _ (UB_nonempty B k)

end P2M_EQ9

namespace P2M_EQ9

lemma nsmul_cast (m d : ℕ) : m • ((d : ℕ) : WithBot ℕ∞) = ((m * d : ℕ) : WithBot ℕ∞) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul, ih, Nat.succ_mul]
    push_cast
    rfl

lemma cast_le_cast {a b : ℕ} (h : ((a : ℕ) : WithBot ℕ∞) ≤ ((b : ℕ) : WithBot ℕ∞)) : a ≤ b := by
  exact_mod_cast h

lemma iter {n : ℕ} (B : Architecture n) (r : ℕ) :
    ∀ i : ℕ, dimB B (2 ^ (r + i)) ≤ 2 ^ i • dimB B (2 ^ r) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : dimB B (2 ^ (r + (i + 1))) ≤ 2 • dimB B (2 ^ (r + i)) := by
      rw [← add_assoc, pow_succ, mul_two, two_nsmul]
      exact eq_7 B _ _
    calc dimB B (2 ^ (r + (i + 1))) ≤ 2 • dimB B (2 ^ (r + i)) := h1
      _ ≤ 2 • (2 ^ i • dimB B (2 ^ r)) := nsmul_le_nsmul_right ih 2
      _ = 2 ^ (i + 1) • dimB B (2 ^ r) := by rw [smul_smul, pow_succ, mul_comm]

lemma partA (n : ℕ) (B : Architecture n) (c₁ k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ (2 * n)) :
    dimB B (2 ^ Nat.log 2 k) ≤ dimB B k ∧
      (∀ j : ℕ, Nat.log 2 k ≤ j → j < 2 * n + c₁ →
        dimB B (2 ^ (j + 1)) ≤ 2 • dimB B (2 ^ j)) ∧
      dimB B (2 ^ (2 * n + c₁)) ≤ 2 ^ (2 * n + c₁ - Nat.log 2 k) • dimB B (2 ^ Nat.log 2 k) := by
  have hr : Nat.log 2 k ≤ 2 * n + c₁ := by
    have : Nat.log 2 k ≤ 2 * n := by
      calc Nat.log 2 k ≤ Nat.log 2 (2 ^ (2 * n)) := Nat.log_mono_right hk2
        _ = 2 * n := Nat.log_pow (by norm_num) _
    omega
  refine ⟨sec3_dimB_monotone B (Nat.pow_log_le_self 2 (by omega)), fun j _ _ => ?_, ?_⟩
  · rw [pow_succ, mul_two, two_nsmul]
    exact eq_7 B _ _
  · have := iter B (Nat.log 2 k) (2 * n + c₁ - Nat.log 2 k)
    rwa [Nat.add_sub_cancel' hr] at this

lemma nat_bound (n c₁ r k d : ℕ) (hn : 1 ≤ n) (hr : r ≤ 2 * n + c₁) (hkr : k < 2 ^ (r + 1))
    (h : 2 ^ (2 * n) - 1 ≤ 2 ^ (2 * n + c₁ - r) * d) : k < 2 ^ (c₁ + 2) * d := by
  set E := 2 * n + c₁ - r with hE
  have hrE : r + E = 2 * n + c₁ := by omega
  have h1 : 2 ^ (2 * n - 1) ≤ 2 ^ (2 * n) - 1 := by
    have e : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have : 1 ≤ 2 ^ (2 * n - 1) := Nat.one_le_two_pow
    omega
  have h2 : 2 ^ (2 * n - 1) ≤ 2 ^ E * d := le_trans h1 h
  have h3 : 2 ^ (r + 1) * 2 ^ (2 * n - 1) ≤ 2 ^ (r + 1) * (2 ^ E * d) :=
    Nat.mul_le_mul_left _ h2
  have e1 : 2 ^ (r + 1) * 2 ^ (2 * n - 1) = 2 ^ (2 * n) * 2 ^ r := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have e2 : 2 ^ (r + 1) * (2 ^ E * d) = 2 ^ (2 * n) * (2 ^ (c₁ + 1) * d) := by
    rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]; congr 2; omega
  rw [e1, e2] at h3
  have h4 : 2 ^ r ≤ 2 ^ (c₁ + 1) * d := Nat.le_of_mul_le_mul_left h3 (by positivity)
  calc k < 2 ^ (r + 1) := hkr
    _ = 2 * 2 ^ r := by rw [pow_succ]; ring
    _ ≤ 2 * (2 ^ (c₁ + 1) * d) := Nat.mul_le_mul_left _ h4
    _ = 2 ^ (c₁ + 2) * d := by rw [pow_succ 2 (c₁ + 1)]; ring

end P2M_EQ9

open P2M_EQ9

/-- Eq. (9) (arXiv:2205.05668v1, p. 2). With `r = ⌊log₂ k⌋`:
(a) for every `c₁` and `1 ≤ k ≤ 2^{2n}`,
`d^B(k) ≥ d^B(2^r)`, `d^B(2^j) ≥ d^B(2^{j+1})/2` for `r ≤ j < 2n + c₁`, and
`d^B(2^r) ≥ d^B(2^{2n+c₁}) / 2^{2n+c₁−r}` (divisions written as multiplications);
(b) there is a constant `c₂ > 0` such that for every `n ≥ 2`, every architecture `B` with all
two-qubit gates in `U^B(1)` and every `1 ≤ k ≤ 2^{2n}`, `d^B(k) > c₂ k`. -/
theorem solution :
    (∀ (n : ℕ) (B : Architecture n) (c₁ k : ℕ), 1 ≤ k → k ≤ 2 ^ (2 * n) →
      dimB B (2 ^ Nat.log 2 k) ≤ dimB B k ∧
      (∀ j : ℕ, Nat.log 2 k ≤ j → j < 2 * n + c₁ →
        dimB B (2 ^ (j + 1)) ≤ 2 • dimB B (2 ^ j)) ∧
      dimB B (2 ^ (2 * n + c₁)) ≤ 2 ^ (2 * n + c₁ - Nat.log 2 k) • dimB B (2 ^ Nat.log 2 k)) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n → ∀ B : Architecture n, TwoQubitGates n ⊆ UB B 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (2 * n) →
        ∃ d : ℕ, dimB B k = (d : WithBot ℕ∞) ∧ c₂ * k < d) := by
  refine ⟨fun n B c₁ k hk1 hk2 => partA n B c₁ k hk1 hk2, ?_⟩
  obtain ⟨⟨c₁, h8⟩, hSU⟩ := eq_8
  refine ⟨1 / 2 ^ (c₁ + 2), by positivity, fun n hn B hB k hk1 hk2 => ?_⟩
  obtain ⟨d, hd⟩ := dimB_nat B k
  refine ⟨d, hd, ?_⟩
  obtain ⟨hmono, -, hchain⟩ := partA n B c₁ k hk1 hk2
  have hle : dimSet (SUset n) ≤ 2 ^ (2 * n + c₁ - Nat.log 2 k) • dimB B k :=
    calc dimSet (SUset n) ≤ dimB B (2 ^ (2 * n + c₁)) := h8 n hn B hB
      _ ≤ 2 ^ (2 * n + c₁ - Nat.log 2 k) • dimB B (2 ^ Nat.log 2 k) := hchain
      _ ≤ 2 ^ (2 * n + c₁ - Nat.log 2 k) • dimB B k := nsmul_le_nsmul_right hmono _
  rw [hSU n, hd, nsmul_cast] at hle
  have hnat := cast_le_cast hle
  have hr : Nat.log 2 k ≤ 2 * n + c₁ := by
    have : Nat.log 2 k ≤ 2 * n := by
      calc Nat.log 2 k ≤ Nat.log 2 (2 ^ (2 * n)) := Nat.log_mono_right hk2
        _ = 2 * n := Nat.log_pow (by norm_num) _
    omega
  have hkr : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hb := nat_bound n c₁ (Nat.log 2 k) k d (by omega) hr hkr hnat
  have hbR : (k : ℝ) < 2 ^ (c₁ + 2) * d := by exact_mod_cast hb
  have h2 : (0 : ℝ) < 2 ^ (c₁ + 2) := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ h2]
  linarith
