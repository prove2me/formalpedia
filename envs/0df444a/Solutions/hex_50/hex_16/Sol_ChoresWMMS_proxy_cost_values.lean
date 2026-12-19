-- Prove2me | solution 1 for ChoresWMMS.proxy_cost_values
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:14:28.249553+00:00
-- url     : https://prove2.me/submissions/8ad278a9-9307-4f0e-aacf-bec86f4d5f4b

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS
namespace PCV

open Finset

variable {n m : ℕ}

theorem pc_eq (I : Instance (Fin n) (Fin m)) (r h : ℕ) :
    proxyCost I r h =
      let S := (Icc r (numGroups I)).filter fun q =>
        (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ)
      if hS : S.Nonempty then groupWeight I (S.min' hS) else 0 := rfl

theorem sum_mono (I : Instance (Fin n) (Fin m)) (r a b : ℕ) (hab : a ≤ b) :
    ∑ s ∈ Icc r a, (groupSize I s : ℝ) ≤ ∑ s ∈ Icc r b, (groupSize I s : ℝ) := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx; rw [mem_Icc] at *; omega
  · intro _ _ _; positivity

end PCV
end ChoresWMMS

open ChoresWMMS ChoresWMMS.PCV Finset in
theorem solution {n m : ℕ} (I : ChoresWMMS.Instance (Fin n) (Fin m)) (r h : ℕ) :
    (∀ q : ℕ, r ≤ q → q ≤ numGroups I →
      (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ) →
      (q = r ∨ threshold I r + ∑ s ∈ Icc r (q - 1), (groupSize I s : ℝ) < h) →
      proxyCost I r h = groupWeight I q) ∧
    (threshold I r + ∑ s ∈ Icc r (numGroups I), (groupSize I s : ℝ) < h →
      proxyCost I r h = 0) := by
  set S := (Icc r (numGroups I)).filter fun q =>
        (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ) with hSdef
  have e : proxyCost I r h = if hS : S.Nonempty then groupWeight I (S.min' hS) else 0 :=
    pc_eq I r h
  refine ⟨?_, ?_⟩
  · intro q hrq hqk hle hlow
    have hq : q ∈ S := by rw [hSdef, mem_filter, mem_Icc]; exact ⟨⟨hrq, hqk⟩, hle⟩
    have hS : S.Nonempty := ⟨q, hq⟩
    rw [e, dif_pos hS]
    congr 1
    apply le_antisymm (S.min'_le q hq)
    apply S.le_min'
    intro y hy
    rw [hSdef, mem_filter, mem_Icc] at hy
    by_contra hlt
    push Not at hlt
    rcases hlow with hqr | hlow
    · omega
    · have := sum_mono I r y (q - 1) (by omega)
      linarith [hy.2]
  · intro hgt
    have hS : ¬ S.Nonempty := by
      rintro ⟨y, hy⟩
      rw [hSdef, mem_filter, mem_Icc] at hy
      have := sum_mono I r y (numGroups I) hy.1.2
      linarith [hy.2]
    rw [e, dif_neg hS]
