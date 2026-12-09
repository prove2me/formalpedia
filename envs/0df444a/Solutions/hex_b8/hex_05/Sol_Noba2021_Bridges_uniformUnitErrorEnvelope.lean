-- Prove2me | solution 1 for Noba2021.Bridges.uniformUnitErrorEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:21:39.510379+00:00
-- url     : https://prove2.me/submissions/a69df993-837a-4299-bfcd-8086d429ca12

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (R : ℝ → ℝ → ℝ)
    (hB : ∀ t, t>0 → t ≤ 1 → BddAbove (range (fun x => |R t x|/t)))
    (h : ∀ ε>0, ∃ δ>0, ∀ t, 0<t → t<δ → ∀ x, |R t x|≤t*ε) :
    ∃ e : ℝ → ℝ,
      (∀ t, 0≤e t) ∧ Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0) ∧
        ∀ t, 0<t → t ≤ 1 → ∀ x, |R t x|≤t*e t := by
  let e (t : ℝ) := if 0<t ∧ t ≤ 1 then sSup (range (fun x => |R t x|/t)) else 0
  have H (t : ℝ) (ht : 0<t ∧ t ≤ 1) (x : ℝ) : |R t x|/t≤e t := by
    unfold e
    rw [if_pos ht]
    exact le_csSup (hB t ht.1 ht.2) (mem_range_self x)
  have he (t : ℝ) : 0≤e t := by
    by_cases ht : 0<t ∧ t ≤ 1
    · exact (div_nonneg (abs_nonneg _) ht.1.le).trans (H t ht 0)
    · exact le_of_eq (if_neg ht).symm
  refine ⟨e,he,?_ ,fun t ht h₁ x => ?_⟩
  · rw [tendsto_order]
    constructor
    · intro a ha
      exact Eventually.of_forall (fun t => ha.trans_le (he t))
    · intro a ha
      obtain ⟨δ,hδ,hb⟩ := h (a/2) (by linarith)
      have hd : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t<δ :=
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)
      have hi : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < 1 :=
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
      filter_upwards [hd,self_mem_nhdsWithin,hi] with t ht ht' hi
      have ht₀ : 0<t := ht'
      unfold e
      rw [if_pos ⟨ht₀,hi.le⟩]
      refine lt_of_le_of_lt (b := a/2) (csSup_le (range_nonempty _) ?_) (by linarith)
      rintro u ⟨x,rfl⟩
      exact (div_le_iff₀ ht₀).mpr (by rw [mul_comm]; exact hb t ht₀ ht x)
  · exact (div_le_iff₀ ht).mp (H t ⟨ht,h₁⟩ x) |>.trans_eq (mul_comm _ _)
