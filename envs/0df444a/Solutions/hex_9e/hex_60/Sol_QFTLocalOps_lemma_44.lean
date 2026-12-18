-- Prove2me | solution 1 for QFTLocalOps.lemma_44
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:25:43.195492+00:00
-- url     : https://prove2.me/submissions/92796f74-f4c7-40a7-b9ea-cb6f14b60585

import Mathlib
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl

open Filter

open QFTLocalOps

namespace QL44

open Filter Topology

lemma strong_of_dense {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : ℕ → H) (he : DenseRange e) (d : ℕ → H →L[ℂ] H) (d₀ : H →L[ℂ] H)
    (B : ℝ) (hB : ∀ j, ‖d j‖ ≤ B)
    (hconv : ∀ k j, k ≤ j → ‖d j (e k) - d₀ (e k)‖ < 1 / ((j : ℝ) + 1)) :
    StrongTendsto d atTop d₀ := by
  intro v
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  set K := B + ‖d₀‖ + 1 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨k, hk⟩ := he.exists_dist_lt v (show 0 < ε / (3 * K) by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / ε)
  refine ⟨max k N, fun j hj => ?_⟩
  have hkj : k ≤ j := le_trans (le_max_left _ _) hj
  have hNj : N ≤ j := le_trans (le_max_right _ _) hj
  have h1 := hconv k j hkj
  have h2 : 1 / ((j : ℝ) + 1) < ε / 3 := by
    have hj3 : 3 / ε < (j : ℝ) + 1 := by
      calc 3 / ε < N := hN
        _ ≤ j := by exact_mod_cast hNj
        _ < j + 1 := by linarith
    rw [div_lt_iff₀ hε] at hj3
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [dist_eq_norm]
  have hvk : ‖v - e k‖ < ε / (3 * K) := by rw [← dist_eq_norm]; exact hk
  have hsplit : d j v - d₀ v = d j (v - e k) + (d j (e k) - d₀ (e k)) + d₀ (e k - v) := by
    simp only [map_sub]; abel
  have hA : ‖d j (v - e k)‖ ≤ B * ‖v - e k‖ :=
    le_trans ((d j).le_opNorm _) (by gcongr; exact hB j)
  have hC : ‖d₀ (e k - v)‖ ≤ ‖d₀‖ * ‖v - e k‖ := by
    calc ‖d₀ (e k - v)‖ ≤ ‖d₀‖ * ‖e k - v‖ := (d₀).le_opNorm _
      _ = ‖d₀‖ * ‖v - e k‖ := by rw [norm_sub_rev]
  have hKe : (B + ‖d₀‖) * ‖v - e k‖ ≤ ε / 3 := by
    calc (B + ‖d₀‖) * ‖v - e k‖ ≤ K * (ε / (3 * K)) := by
          apply mul_le_mul (by linarith) hvk.le (norm_nonneg _) (by positivity)
      _ = ε / 3 := by field_simp
  calc ‖d j v - d₀ v‖ = ‖d j (v - e k) + (d j (e k) - d₀ (e k)) + d₀ (e k - v)‖ := by
        rw [hsplit]
    _ ≤ ‖d j (v - e k)‖ + ‖d j (e k) - d₀ (e k)‖ + ‖d₀ (e k - v)‖ := norm_add₃_le
    _ < ε := by nlinarith

end QL44

open QL44 in
/-- arXiv:2607.12976v2, Lemma 44, p. 41, corrected to bounded nets. Let `(c_α)_α` be a net (indexed
by a nonempty directed set) of bounded operators on a separable Hilbert space `H`, uniformly
bounded in norm, such that `s-lim c_α = c` and `s-lim c_α^* = c^*` for some `c ∈ B(H)`. Then there
is a sequence `(c_{α_j})_{j ∈ ℕ}` taken from the net with `s-lim_j c_{α_j} = c` and
`s-lim_j c_{α_j}^* = c^*`. (Without the uniform bound the statement is false: see DISPROOF.md.) -/
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)]
    [Nonempty ι] (c : ι → H →L[ℂ] H) (c₀ : H →L[ℂ] H) (hbdd : ∃ B : ℝ, ∀ α, ‖c α‖ ≤ B)
    (hc : StrongTendsto c atTop c₀) (hcstar : StrongTendsto (fun α => star (c α)) atTop (star c₀)) :
    ∃ α : ℕ → ι, StrongTendsto (fun j => c (α j)) atTop c₀ ∧
      StrongTendsto (fun j => star (c (α j))) atTop (star c₀) := by
  classical
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨e, he⟩ := TopologicalSpace.exists_dense_seq H
  have hev : ∀ j : ℕ, ∀ᶠ α in atTop, ∀ k ∈ Finset.range (j + 1),
      ‖c α (e k) - c₀ (e k)‖ < 1 / ((j : ℝ) + 1) ∧
        ‖star (c α) (e k) - star c₀ (e k)‖ < 1 / ((j : ℝ) + 1) := by
    intro j
    rw [Filter.eventually_all_finset]
    intro k _
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have h1 := (Metric.tendsto_nhds.mp (hc (e k))) _ hpos
    have h2 := (Metric.tendsto_nhds.mp (hcstar (e k))) _ hpos
    filter_upwards [h1, h2] with α ha1 ha2
    rw [dist_eq_norm] at ha1 ha2
    exact ⟨ha1, ha2⟩
  choose α hα using fun j => (hev j).exists
  refine ⟨α, ?_, ?_⟩
  · apply strong_of_dense e he _ c₀ B (fun j => hB (α j))
    intro k j hkj
    exact ((hα j) k (Finset.mem_range.mpr (by omega))).1
  · apply strong_of_dense e he _ (star c₀) B (fun j => by rw [norm_star]; exact hB (α j))
    intro k j hkj
    exact ((hα j) k (Finset.mem_range.mpr (by omega))).2
