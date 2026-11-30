-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_cadlag_no_upward_fine_cells
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:24:21.89169+00:00
-- url     : https://prove2.me/submissions/6d6d5fbf-d4f0-4df6-b2fc-2931a4b20aff

import Mathlib
import Theorems.hex_59.hex_b6.Thm_AvramDividend_Classical_avram_p2_h_cadlag_bounded_endpoint_has_convergent_subsequence
import Theorems.hex_e4.hex_d9.Thm_AvramDividend_Classical_avram_p2_h_cadlag_left_endpoint_limit_of_vanishing_real_mesh_width
import Theorems.hex_54.hex_fd.Thm_AvramDividend_Classical_avram_p2_h_cadlag_large_shrinking_cells_have_crossing_subsequence
import Theorems.hex_38.hex_59.Thm_AvramDividend_Classical_avram_p2_34dbea70_shrinking_cell_increment_converges_to_actual_jump
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    (Y : ℝ≥0 → ℝ) (T : ℝ≥0)
    (a b : ℕ → ℕ → ℝ≥0)
    (hab : ∀ n i, a n i ≤ b n i)
    (hbound : ∀ n i, b n i ≤ T)
    (hwidth : ∀ (is ns : ℕ → ℕ), Tendsto ns atTop (atTop : Filter ℕ) →
      Tendsto (fun k => (b (ns k) (is k) : ℝ) - (a (ns k) (is k) : ℝ)) atTop (𝓝 (0 : ℝ)))
    (hL : ∀ t, t ≤ T → Tendsto Y (𝓝[<] t) (𝓝 (Function.leftLim Y t)))
    (hR : ∀ t, t ≤ T → ContinuousWithinAt Y (Ici t) t)
    (hjump : ∀ t, 0 < t → t ≤ T → Y t - Function.leftLim Y t ≤ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, Y (b n i) - Y (a n i) < ε := by 
  classical
  by_contra hn
  rw [Filter.eventually_atTop] at hn
  push_neg at hn
  choose ns hns using hn
  choose is hi using fun k => (hns k).2
  have hnsT : Tendsto ns atTop (atTop : Filter ℕ) :=
    Filter.tendsto_atTop.2 (fun j => Filter.eventually_atTop.2 ⟨j,fun k hk => hk.trans (hns k).1⟩)
  let A : ℕ → ℝ≥0 := fun k => a (ns k) (is k)
  let B : ℕ → ℝ≥0 := fun k => b (ns k) (is k)
  have hgap : Tendsto (fun k => (B k : ℝ) - (A k : ℝ)) atTop (𝓝 0) := hwidth is ns hnsT
  obtain ⟨t,ht,φ,hφ,hb⟩ := avram_p2_h_cadlag_bounded_endpoint_has_convergent_subsequence T B
    (fun k => hbound (ns k) (is k))
  have hg := hgap.comp hφ.tendsto_atTop
  have ha := avram_p2_h_cadlag_left_endpoint_limit_of_vanishing_real_mesh_width (A ∘ φ) (B ∘ φ) t hb hg
  have hlarge : ∀ n, ε ≤ |Y ((B ∘ φ) n) - Y ((A ∘ φ) n)| :=
    fun n => (hi (φ n)).trans (le_abs_self _)
  obtain ⟨ψ,hψ,hcross,_⟩ := avram_p2_h_cadlag_large_shrinking_cells_have_crossing_subsequence
    Y t (A ∘ φ) (B ∘ φ) (fun n => hab _ _) ha hb (hL t ht) (hR t ht) ε hε hlarge
  have hal : Tendsto ((A ∘ φ) ∘ ψ) atTop (𝓝[<] t) := tendsto_nhdsWithin_iff.mpr ⟨ha.comp hψ,Filter.Eventually.of_forall fun n => (hcross n).1⟩
  have hbr : Tendsto ((B ∘ φ) ∘ ψ) atTop (𝓝[≥] t) := tendsto_nhdsWithin_iff.mpr ⟨hb.comp hψ,Filter.Eventually.of_forall fun n => (hcross n).2⟩
  have hlim := avram_p2_34dbea70_shrinking_cell_increment_converges_to_actual_jump
    Y t ((A ∘ φ) ∘ ψ) ((B ∘ φ) ∘ ψ) hal hbr (hL t ht) (hR t ht)
  have hpos : ε ≤ Y t - Function.leftLim Y t := ge_of_tendsto hlim
    (Filter.Eventually.of_forall fun n => hi (φ (ψ n)))
  have ht0 : 0 < t := lt_of_le_of_lt zero_le (hcross 0).1
  linarith [hjump t ht0 ht]
