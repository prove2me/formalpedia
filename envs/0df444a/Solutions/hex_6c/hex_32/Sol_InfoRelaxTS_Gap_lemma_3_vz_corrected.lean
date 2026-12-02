-- Prove2me | solution 1 for InfoRelaxTS.Gap.lemma_3_vz_corrected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:49:48.337358+00:00
-- url     : https://prove2.me/submissions/eb682f59-2f44-47f9-bbbe-bf8a5f2fd4ec

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap.L3VZ

theorem mem_allocSet' {K : ℕ} (n : ℕ) (m : Fin K → ℕ) : m ∈ allocSet K n ↔ ∑ b, m b = n := by
  simp [allocSet, Finset.Nat.mem_antidiagonalTuple]

theorem payoff_move {K : ℕ} (f : Fin K → ℕ → ℝ) (N : Fin K → ℕ) (A b : Fin K) (hb : b ≠ A)
    (hA : 1 ≤ N A) :
    allocPayoff f (Function.update (Function.update N A (N A - 1)) b (N b + 1)) =
      allocPayoff f N - f A (N A - 1) + f b (N b) := by
  set N' := Function.update (Function.update N A (N A - 1)) b (N b + 1) with hN'
  have hd : allocPayoff f N' - allocPayoff f N =
      ∑ c, (∑ i ∈ Finset.range (N' c), f c i - ∑ i ∈ Finset.range (N c), f c i) := by
    unfold allocPayoff; rw [Finset.sum_sub_distrib]
  rw [Finset.sum_eq_add_of_mem A b (Finset.mem_univ A) (Finset.mem_univ b) hb.symm
    (fun c _ hc => by
      have h1 : N' c = N c := by
        rw [hN', Function.update_of_ne hc.2, Function.update_of_ne hc.1]
      rw [h1, sub_self])] at hd
  have hNA : N' A = N A - 1 := by rw [hN', Function.update_of_ne hb.symm, Function.update_self]
  have hNb : N' b = N b + 1 := by rw [hN', Function.update_self]
  rw [hNA, hNb, Finset.sum_range_succ] at hd
  have hA' : N A = (N A - 1) + 1 := by omega
  have e : ∑ i ∈ Finset.range (N A), f A i =
      ∑ i ∈ Finset.range (N A - 1), f A i + f A (N A - 1) := by
    conv_lhs => rw [hA']
    rw [Finset.sum_range_succ]
  rw [e] at hd
  linarith

theorem mem_allocSet_move {K : ℕ} (n : ℕ) (N : Fin K → ℕ) (hN : N ∈ allocSet K n) (A b : Fin K)
    (hb : b ≠ A) (hA : 1 ≤ N A) :
    Function.update (Function.update N A (N A - 1)) b (N b + 1) ∈ allocSet K n := by
  rw [mem_allocSet'] at hN ⊢
  have h1 := Finset.add_sum_erase Finset.univ N (Finset.mem_univ A)
  have h2 := Finset.add_sum_erase (Finset.univ.erase A) N
    (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)
  set N' := Function.update (Function.update N A (N A - 1)) b (N b + 1) with hN'
  have h3 := Finset.add_sum_erase Finset.univ N' (Finset.mem_univ A)
  have h4 := Finset.add_sum_erase (Finset.univ.erase A) N'
    (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)
  have h5 : ∑ c ∈ (Finset.univ.erase A).erase b, N' c =
      ∑ c ∈ (Finset.univ.erase A).erase b, N c := by
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcb : c ≠ b := Finset.ne_of_mem_erase hc
    have hcA : c ≠ A := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
    rw [hN', Function.update_of_ne hcb, Function.update_of_ne hcA]
  have hNA : N' A = N A - 1 := by rw [hN', Function.update_of_ne hb.symm, Function.update_self]
  have hNb : N' b = N b + 1 := by rw [hN', Function.update_self]
  omega

theorem main {K : ℕ} [NeZero K] (M : NEFModel K)
    (sel : (Fin K → ℝ) → Fin K) (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ))
    (hsel : IsArgmaxSel sel) (hasel : IsOptAllocSel asel)
    (y : Fin K → ℝ × ℝ) (ω : Outcome K) (n : ℕ) (b : Fin K) :
    ∃ N ∈ allocSet K (n + 1), 1 ≤ N b ∧
      allocPayoff (fun a i => muHat M y a i ω) (asel (n + 1) (fun a i => muHat M y a i ω)) -
          allocPayoff (fun a i => muHat M y a i ω) N ≤
        if asel (n + 1) (fun a i => muHat M y a i ω) b = 0 then
          (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
              (fun k => muHat M y (sel (fun a =>
                ((asel (n + 1) (fun a i => muHat M y a i ω) a : ℕ) : ℝ))) k ω) -
            muHat M y b 0 ω
        else 0 := by
  set m : Fin K → ℕ → ℝ := fun a i => muHat M y a i ω with hm
  set N := asel (n + 1) m with hNdef
  set A := sel (fun a => ((N a : ℕ) : ℝ)) with hAdef
  obtain ⟨hNmem, hopt⟩ := hasel (n + 1) m
  have hsum := (mem_allocSet' (n + 1) N).mp hNmem
  -- the most-pulled arm is pulled at least once
  have hApos : 1 ≤ N A := by
    obtain ⟨c, hc⟩ : ∃ c, 1 ≤ N c := by
      by_contra h
      push Not at h
      have : ∑ c, N c = 0 := Finset.sum_eq_zero fun c _ => by have := h c; omega
      omega
    have := hsel (fun a => ((N a : ℕ) : ℝ)) c
    exact hc.trans (by exact_mod_cast this)
  by_cases hb0 : N b = 0
  · have hbA : b ≠ A := by intro h; rw [h] at hb0; omega
    refine ⟨Function.update (Function.update N A (N A - 1)) b (N b + 1),
      mem_allocSet_move (n + 1) N hNmem A b hbA hApos, by rw [Function.update_self]; omega, ?_⟩
    rw [if_pos hb0, payoff_move m N A b hbA hApos, hb0]
    have hNA : N A - 1 ∈ Finset.range (n + 1) := by
      have := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ A)
      rw [Finset.mem_range]; omega
    have h2 := Finset.le_sup' (fun k => muHat M y A k ω) hNA
    simp only [hm] at h2 ⊢
    linarith
  · refine ⟨N, hNmem, by omega, ?_⟩
    rw [if_neg hb0, sub_self]

end InfoRelaxTS.Gap.L3VZ

open InfoRelaxTS.Gap in
theorem solution {K : ℕ} [NeZero K] (M : NEFModel K)
    (sel : (Fin K → ℝ) → Fin K) (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ))
    (hsel : IsArgmaxSel sel) (hasel : IsOptAllocSel asel)
    (y : Fin K → ℝ × ℝ) (ω : Outcome K) (n : ℕ) (b : Fin K) :
    ∃ N ∈ allocSet K (n + 1), 1 ≤ N b ∧
      allocPayoff (fun a i => muHat M y a i ω) (asel (n + 1) (fun a i => muHat M y a i ω)) -
          allocPayoff (fun a i => muHat M y a i ω) N ≤
        if asel (n + 1) (fun a i => muHat M y a i ω) b = 0 then
          (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
              (fun k => muHat M y (sel (fun a =>
                ((asel (n + 1) (fun a i => muHat M y a i ω) a : ℕ) : ℝ))) k ω) -
            muHat M y b 0 ω
        else 0 :=
  InfoRelaxTS.Gap.L3VZ.main M sel asel hsel hasel y ω n b
