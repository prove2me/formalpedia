-- Prove2me | solution 1 for PauliMixedness.Randomized.randomized_pauli_mixedness_tester
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:57:47.458524+00:00
-- url     : https://prove2.me/submissions/d79350d9-60ac-47b5-8b57-6b0dbd0c3264

import Theorems.hex_24.hex_1e.Thm_PauliMixedness_Randomized_Aux_base_tester
import Theorems.hex_26.hex_f3.Thm_PauliMixedness_Randomized_Aux_protocol_combine
import Theorems.hex_d3.hex_05.Thm_PauliMixedness_Randomized_Aux_accept_prob_bounds
import Theorems.hex_b7.hex_1a.Thm_PauliMixedness_Randomized_Aux_majority_tail
import Theorems.hex_98.hex_e1.Thm_PauliMixedness_Randomized_Aux_trace_norm_energy
import Theorems.hex_3a.hex_56.Thm_PauliMixedness_Randomized_Aux_outcome_facts

open PauliMixedness.Randomized

namespace PauliMixedness.Randomized.MainProof

/-- A zero-copy protocol accepting with constant probability c. -/
noncomputable def constProtocol (N : ℕ) (c : Set.Icc (0 : ℝ) 1) : PauliProtocol N 0 where
  scheduleLaw := PMF.pure (fun i => i.elim0)
  accept := fun _ _ => c

lemma constProtocol_accept (N : ℕ) (c : Set.Icc (0 : ℝ) 1) (ρ : Operator N) :
    acceptProbability (constProtocol N c) ρ = c := by
  unfold acceptProbability constProtocol
  have hs : ∀ s : Schedule N 0, s = (fun i => i.elim0) := fun s => funext (fun i => i.elim0)
  rw [Fintype.sum_eq_single (fun i => i.elim0) (fun s hs' => absurd (hs s) hs')]
  rw [Fintype.sum_eq_single (fun i => i.elim0) (fun x hx => absurd (funext (fun i => i.elim0)) hx)]
  simp [mass]

lemma mm_facts (N : ℕ) (hN : 1 ≤ N) :
    (∀ P x, 0 ≤ outcomeMass (maximallyMixed N) P x) ∧
    (∀ P : Setting N, ∑ x, outcomeMass (maximallyMixed N) P x = 1) := by
  have hm : ∀ P x, outcomeMass (maximallyMixed N) P x = ((2 : ℝ)^N)⁻¹ :=
    (PauliMixedness.Randomized.Aux.outcome_facts N hN).2
  refine ⟨fun P x => by rw [hm]; positivity, fun P => ?_⟩
  simp only [hm, Finset.sum_const, Finset.card_univ]
  simp [Cube]

end PauliMixedness.Randomized.MainProof

open PauliMixedness.Randomized.MainProof in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ ≤ 1 →
        ∃ (n : ℕ) (A : PauliProtocol N n),
          n ≤ ⌈C * (N : ℝ)^5 * Real.sqrt 10 ^ N / ε^2 * Real.log (1 / δ)⌉₊ ∧
          1 - δ ≤ acceptProbability A (maximallyMixed N) ∧
          ∀ ρ : Operator N, QAlgorithms.IsDensityMatrix ρ →
            ε ≤ QAlgorithms.traceNorm (ρ - maximallyMixed N) →
            1 - δ ≤ 1 - acceptProbability A ρ := by
  obtain ⟨C, hC, hT⟩ := PauliMixedness.Randomized.Aux.base_tester
  refine ⟨21 * C, by positivity, ?_⟩
  intro N hN ε δ hε hδ hδ1
  by_cases h2 : 2 < ε
  · refine ⟨0, constProtocol N ⟨1, by norm_num, by norm_num⟩, Nat.zero_le _, ?_, ?_⟩
    · rw [constProtocol_accept]; simp; linarith
    · intro ρ hρ hfar
      have := (PauliMixedness.Randomized.Aux.trace_norm_energy N ρ hρ).2
      linarith
  push Not at h2
  by_cases hδh : 1 / 2 ≤ δ
  · refine ⟨0, constProtocol N ⟨1 / 2, by norm_num, by norm_num⟩, Nat.zero_le _, ?_, ?_⟩
    · rw [constProtocol_accept]; simp; linarith
    · intro ρ hρ hfar
      rw [constProtocol_accept]; simp; linarith
  push Not at hδh
  obtain ⟨n, A, hn, hnull, halt⟩ := hT N hN ε hε h2
  set R := krawtRepetitions δ with hR
  let F : (Fin R → Bool) → Set.Icc (0 : ℝ) 1 := fun c =>
    ⟨if R < 2 * (Finset.univ.filter (fun r => c r = true)).card then (1 : ℝ) else 0,
      by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩
  obtain ⟨B, hB⟩ := PauliMixedness.Randomized.Aux.protocol_combine (fun _ : Fin R => n)
    (fun _ => A) F
  have hRdef : R = 2 * ⌈8 * Real.log (1 / δ)⌉₊ + 1 := by
    rw [hR]; unfold krawtRepetitions; rw [if_neg (by linarith)]
  have hL2 : Real.log 2 ≤ Real.log (1 / δ) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hRle : (R : ℝ) ≤ 21 * Real.log (1 / δ) := by
    rw [hRdef]; push_cast
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 * Real.log (1 / δ) by linarith)
    nlinarith
  refine ⟨∑ _r : Fin R, n, B, ?_, ?_, ?_⟩
  · have hsum : ((∑ _r : Fin R, n : ℕ) : ℝ) = (R : ℝ) * n := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hX : (((∑ _r : Fin R, n : ℕ)) : ℝ) ≤
        21 * C * (N : ℝ)^5 * Real.sqrt 10 ^ N / ε^2 * Real.log (1 / δ) := by
      rw [hsum]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hX0 : 0 ≤ C * (N : ℝ)^5 * Real.sqrt 10 ^ N / ε^2 := by
        apply div_nonneg _ (by positivity); exact mul_nonneg (mul_nonneg hC.le (by positivity)) (by positivity)
      calc (R : ℝ) * n ≤ (21 * Real.log (1 / δ)) * (C * (N : ℝ)^5 * Real.sqrt 10 ^ N / ε^2) :=
            mul_le_mul hRle hn hn0 (by linarith)
        _ = _ := by ring
    exact_mod_cast hX.trans (Nat.le_ceil _)
  · obtain ⟨hm0, hm1⟩ := mm_facts N hN
    rw [hB _ hm1]
    have hq := PauliMixedness.Randomized.Aux.accept_prob_bounds A _ hm0 hm1
    exact ((PauliMixedness.Randomized.Aux.majority_tail δ hδ hδh _ hq.1 hq.2).2 hnull)
  · intro ρ hρ hfar
    obtain ⟨hf, _⟩ := PauliMixedness.Randomized.Aux.outcome_facts N hN
    have h0 : ∀ P x, 0 ≤ outcomeMass ρ P x := fun P x => (hf ρ hρ P).1 x
    have h1 : ∀ P, ∑ x, outcomeMass ρ P x = 1 := fun P => (hf ρ hρ P).2.1
    rw [hB _ h1]
    have hq := PauliMixedness.Randomized.Aux.accept_prob_bounds A _ h0 h1
    have := (PauliMixedness.Randomized.Aux.majority_tail δ hδ hδh _ hq.1 hq.2).1 (halt ρ hρ hfar)
    linarith
