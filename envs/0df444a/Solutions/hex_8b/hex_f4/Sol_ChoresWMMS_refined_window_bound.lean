-- Prove2me | solution 1 for ChoresWMMS.refined_window_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:48:01.129759+00:00
-- url     : https://prove2.me/submissions/f43be5e9-2c18-4bcd-bb42-93236ee8d1de

import Theorems.hex_b6.hex_ad.Thm_ChoresWMMS_window_social_cost_bound
import Theorems.hex_53.hex_80.Thm_ChoresWMMS_tie_break_halving
import Theorems.hex_5b.hex_d6.Thm_ChoresWMMS_algorithm_1_allocation_conditions

open ChoresWMMS Finset

theorem solution {n m : ℕ} [NeZero n] (I : ChoresWMMS.Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (b : Fin n) (h₁ h₂ : ℕ) (h1 : 1 ≤ h₁) (h12 : h₁ ≤ h₂ + 1)
    (hb : ∀ e ∈ itemInterval (m := m) h₁ h₂, b ∈ activeSet I own e) :
    socialCost I own h₂ univ - socialCost I own (h₁ - 1) univ ≤
      I.cost b (itemInterval h₁ h₂) -
        ∑ e ∈ (itemInterval (m := m) h₁ h₂).filter
            (fun e => ∃ a, own e = some a ∧ I.w b < I.w a),
          (own e).elim 0 (fun a => I.v a e) := by
  classical
  obtain ⟨hsc, _⟩ := window_social_cost_bound I own hrun
  have hcond := (algorithm_1_allocation_conditions I own hrun).1
  set c : Fin m → ℝ := fun e => (own e).elim 0 (fun a => I.v a e) with hc
  have hsplit : socialCost I own h₂ univ - socialCost I own (h₁ - 1) univ =
      ∑ e ∈ itemInterval (m := m) h₁ h₂, c e := by
    rw [hsc h₂, hsc (h₁ - 1)]
    unfold itemInterval
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> first | omega | (ring_nf; done) | simp [hc]
  rw [hsplit]
  unfold Instance.cost
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have hbe := hb e he
  rcases hown : own e with _ | a
  · have hv : 0 ≤ I.v b e := hI.1.2 b e
    simp [hc, hown, hv]
  · have hca : c e = I.v a e := by simp [hc, hown]
    have hle : I.v a e ≤ I.v b e := (hcond e a hown).2.2 b hbe
    split_ifs with hS
    · obtain ⟨a', ha', hw⟩ := hS
      obtain rfl : a = a' := Option.some.inj ha'
      have := (tie_break_halving I hI own hrun e a b hown hbe hw).2
      simp only [Option.elim]; rw [hca]; linarith
    · rw [hca]; linarith
