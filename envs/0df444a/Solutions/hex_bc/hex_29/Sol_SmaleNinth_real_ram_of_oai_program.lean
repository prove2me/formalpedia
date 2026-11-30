-- Prove2me | solution 1 for SmaleNinth.real_ram_of_oai_program
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-27T23:36:11.888472+00:00
-- url     : https://prove2.me/submissions/0855b0bf-9d97-4b49-bd7e-eda6f120a8e3

import Theorems.hex_77.hex_36.Thm_SmaleNinth_oai_lp_nonzero_trace_compiler
import Theorems.hex_6f.hex_a4.Thm_SmaleNinth_lp_ram_zero_dimension_wrapper
import Definitions.hex_d3.hex_bc.Def_Polyhedron
import Mathlib.Tactic.Ring

open Matrix LinearOptimization OAI.Optimization.LinearProgramming SmaleNinth

private theorem weakenTime {R : RAMProgram} {input : ℤ → ℝ} {s t : ℕ} {result : Bool}
    (h : RAMDecidesInTime R input s result) (hst : s ≤ t) :
    RAMDecidesInTime R input t result := by
  obtain ⟨steps, hsteps, hhalt⟩ := h
  exact ⟨steps, Nat.le_trans hsteps hst, hhalt⟩

private theorem feasibleNegated {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    (∃ x, Feasible (-A) (-b) x) ↔ (polyhedron A b).Nonempty := by
  change (∃ x, (-A) *ᵥ x ≤ -b) ↔ ∃ x, b ≤ A *ᵥ x
  simp only [Matrix.neg_mulVec, neg_le_neg_iff]

private theorem feasibleOnEmptyDimension {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (h : m = 0 ∨ n = 0) :
    (m = 0 ∨ ∀ i, b i ≤ 0) ↔ (polyhedron A b).Nonempty := by
  rcases h with hm | hn
  · subst m
    constructor
    · intro _
      exact ⟨0, fun i => Fin.elim0 i⟩
    · intro _
      exact Or.inl rfl
  · subst n
    have hzero (x : Fin 0 → ℝ) (i : Fin m) : (A *ᵥ x) i = 0 := by
      simp [Matrix.mulVec, dotProduct]
    constructor
    · rintro (hm | hb)
      · subst m
        exact ⟨0, fun i => Fin.elim0 i⟩
      · refine ⟨0, fun i => ?_⟩
        rw [hzero]
        exact hb i
    · rintro ⟨x, hx⟩
      exact Or.inr fun i => (hx i).trans_eq (hzero x i)

theorem solution (p : RAM.Program) (c e : ℕ) :
    ∃ (R : SmaleNinth.RAMProgram) (C d' : ℕ),
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
        (0 < m → 0 < n →
          ∃ (k : ℕ) (t : Fin (k + 1) → RAM.State ℝ),
            RAM.Trace p (RAM.start [m, n] (lpInput (-A) (-b))) k t ∧
            k ≤ RAM.polyBound c e (m + n) ∧
            ∃ tag : ℕ, (t (Fin.last k)).output = some tag ∧
              (tag = 0 ↔ ∃ x, Feasible (-A) (-b) x)) →
        ∃ result : Bool,
          SmaleNinth.RAMDecidesInTime R (SmaleNinth.encodeLP A b) (C * (m * n + m + 2) ^ d') result ∧
          (result = true ↔ (polyhedron A b).Nonempty) := by
  obtain ⟨Q, D, hsimulate⟩ := SmaleNinth.oai_lp_nonzero_trace_compiler p
  obtain ⟨R, H, hwrap⟩ := SmaleNinth.lp_ram_zero_dimension_wrapper Q
  refine ⟨R, D * (c + 2) ^ 2 + H, (e + 1) + (e + 1), ?_⟩
  intro m n A b htrace
  let N := m * n + m + 2
  let B := N ^ (e + 1)
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hpow : 1 ≤ N ^ e := Nat.succ_le_iff.mpr (Nat.pow_pos (by omega))
  have hNB : N ≤ B := by
    dsimp [B]
    rw [pow_succ]
    simpa using Nat.mul_le_mul_right N hpow
  have hB : 1 ≤ B := Nat.le_trans hN hNB
  have hNBsq : N ≤ B ^ 2 := Nat.le_trans hNB (by
    simpa [pow_two] using Nat.mul_le_mul_left B hB)
  have hbudget : H * N ≤ H * B ^ 2 := Nat.mul_le_mul_left H hNBsq
  have hbound : (D * (c + 2) ^ 2 + H) * N ^ ((e + 1) + (e + 1)) =
      D * ((c + 2) * B) ^ 2 + H * B ^ 2 := by
    rw [pow_add]
    dsimp [B]
    ring
  change ∃ result : Bool,
    RAMDecidesInTime R (encodeLP A b)
      ((D * (c + 2) ^ 2 + H) * N ^ ((e + 1) + (e + 1))) result ∧
    (result = true ↔ (polyhedron A b).Nonempty)
  rw [hbound]
  obtain ⟨hzero, hpositive⟩ := hwrap m n A b
  by_cases hz : m = 0 ∨ n = 0
  · obtain ⟨result, hrun, hresult⟩ := hzero hz
    exact ⟨result, weakenTime hrun (Nat.le_trans hbudget (Nat.le_add_left _ _)),
      hresult.trans (feasibleOnEmptyDimension A b hz)⟩
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  obtain ⟨k, trace, htr, hk, tag, htag, hcorrect⟩ := htrace hm hn
  have hsize : m + n + 1 ≤ N := by
    have hnm : n ≤ m * n := by
      simpa using Nat.mul_le_mul_right n (show 1 ≤ m by omega)
    change m + n + 1 ≤ m * n + m + 2
    omega
  have hkB : k ≤ c * B := by
    apply Nat.le_trans hk
    change c * (m + n + 1) ^ e ≤ c * B
    apply Nat.mul_le_mul_left
    calc
      (m + n + 1) ^ e ≤ N ^ e := Nat.pow_le_pow_left hsize e
      _ ≤ B := by
        dsimp [B]
        rw [pow_succ]
        simpa using Nat.mul_le_mul_left (N ^ e) hN
  have hsum : N + k + 1 ≤ (c + 2) * B := calc
    _ ≤ B + c * B + B := Nat.add_le_add (Nat.add_le_add hNB hkB) hB
    _ = _ := by ring
  have htime : D * (N + k + 1) ^ 2 + H * N ≤
      D * ((c + 2) * B) ^ 2 + H * B ^ 2 :=
    Nat.add_le_add (Nat.mul_le_mul_left D (Nat.pow_le_pow_left hsum 2)) hbudget
  let result := decide (tag = 0)
  have hrun := hpositive hm hn _ result (hsimulate m n A b hm hn k trace tag htr htag)
  exact ⟨result, weakenTime hrun htime,
    (show result = true ↔ tag = 0 by simp [result]).trans
      (hcorrect.trans (feasibleNegated A b))⟩
