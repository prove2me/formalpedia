-- Prove2me | solution 1 for FoundationsML.MultiClass.deep_boosting_margin_rescaling_and_null_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:05:46.882771+00:00
-- url     : https://prove2.me/submissions/97b8dd52-959a-4ab3-8ee3-6f38d762953e

import Mathlib

open Finset in
theorem solution {X L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] {T m : ℕ}
    (h : Fin T → X → L → ℝ) :
    let f : (Fin T → ℝ) → X → L → ℝ := fun α x l => ∑ t, α t * h t x l
    let ρ : (Fin T → ℝ) → X → L → ℝ := fun α x l =>
      f α x l - (univ.erase l).sup' univ_nontrivial.erase_nonempty (fun l' => f α x l')
    (∀ (c : ℝ), 0 < c → ∀ α x l, ρ (c • α) x l = c * ρ α x l) ∧
    (∀ (c : ℝ), 0 < c → ∀ α, {p : X × L | ρ (c • α) p.1 p.2 ≤ 0} = {p : X × L | ρ α p.1 p.2 ≤ 0}) ∧
    (∀ (r : ℝ), 0 < r → ∀ α (x : Fin m → X) (y : Fin m → L),
      (univ.filter fun i => ρ α (x i) (y i) ≤ r) = (univ.filter fun i => ρ (r⁻¹ • α) (x i) (y i) ≤ 1)) ∧
    (∀ α : Fin T → ℝ, (∀ t, 0 ≤ α t) → ∑ t, α t ≤ 1 →
      ∃ α' : Fin (T + 1) → ℝ, (∀ t, 0 ≤ α' t) ∧ ∑ t, α' t = 1 ∧
        ∀ x l, ∑ t, α' t * (Fin.snoc h (fun _ _ => 0) : Fin (T + 1) → X → L → ℝ) t x l = f α x l) := by
  intro f ρ
  have hfs : ∀ (c : ℝ) α x l, f (c • α) x l = c * f α x l := by
    intro c α x l; simp only [f, Pi.smul_apply, smul_eq_mul, mul_sum]; apply sum_congr rfl
    intro t _; ring
  have hsc : ∀ (c : ℝ), 0 < c → ∀ α x l, ρ (c • α) x l = c * ρ α x l := by
    intro c hc α x l
    simp only [ρ, hfs]
    have : (univ.erase l).sup' univ_nontrivial.erase_nonempty (fun l' => c * f α x l') =
        c * (univ.erase l).sup' univ_nontrivial.erase_nonempty (fun l' => f α x l') := by
      apply le_antisymm
      · exact sup'_le _ _ (fun l' hl' => mul_le_mul_of_nonneg_left (le_sup' (fun l' => f α x l') hl') hc.le)
      · obtain ⟨l0, hl0, he⟩ := exists_mem_eq_sup' (univ_nontrivial.erase_nonempty (a := l))
          (fun l' => f α x l')
        rw [he]; exact le_sup' (fun l' => c * f α x l') hl0
    rw [this]; ring
  refine ⟨hsc, ?_, ?_, ?_⟩
  · intro c hc α
    ext p
    simp only [Set.mem_ofPred_eq, hsc c hc]
    constructor
    · intro hp; by_contra hn; push Not at hn; nlinarith
    · intro hp; nlinarith
  · intro r hr α x y
    ext i
    simp only [mem_filter, mem_univ, true_and, hsc r⁻¹ (inv_pos.mpr hr)]
    rw [inv_mul_le_iff₀ hr, mul_one]
  · intro α hα hs
    refine ⟨Fin.snoc α (1 - ∑ t, α t), ?_, ?_, ?_⟩
    · intro t
      refine Fin.lastCases ?_ (fun t => ?_) t
      · simp only [Fin.snoc_last]; linarith
      · simp only [Fin.snoc_castSucc]; exact hα t
    · rw [Fin.sum_univ_castSucc]; simp
    · intro x l
      rw [Fin.sum_univ_castSucc]; simp [f]
