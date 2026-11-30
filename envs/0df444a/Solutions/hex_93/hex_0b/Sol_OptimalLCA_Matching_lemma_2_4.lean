-- Prove2me | solution 1 for OptimalLCA.Matching.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T16:43:18.128007+00:00
-- url     : https://prove2.me/submissions/191ad358-8fcb-406d-86ae-ffddbff02518

import Definitions.hex_6c.hex_e2.Def_OptimalLCA_Matching_Graph
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace OptimalLCA.Matching

/-- Lemma 2.4 (nonisolated vertices). If `G` has `n₀` nonisolated vertices and maximum
degree at most `Δ`, then `n₀ ≤ 2Δ ν_f(G)` and `|E| ≤ 2Δ ν_f(G)`. -/
theorem _root_.solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) (hΔ : 2 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) :
    (numNonisolated G : ℝ) ≤ 2 * (Δ : ℝ) * fracMatchingNumber G ∧
      (G.edgeFinset.card : ℝ) ≤ 2 * (Δ : ℝ) * fracMatchingNumber G := by
  classical
  have hd : 0 < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  let w : Sym2 V → ℝ := fun _ => (Δ : ℝ)⁻¹
  have hw : IsFracMatching G w := by
    refine ⟨fun _ _ => inv_nonneg.mpr hd.le, ?_⟩
    intro v
    rw [← G.incidenceFinset_eq_filter, Finset.sum_const, nsmul_eq_mul, G.card_incidenceFinset_eq_degree]
    change (G.degree v : ℝ) * (Δ : ℝ)⁻¹ ≤ 1
    have hle : (G.degree v : ℝ) ≤ Δ := by exact_mod_cast hdeg v
    simpa only [mul_inv_cancel₀ hd.ne'] using mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hd.le)
  have hB : BddAbove {z : ℝ | ∃ f : Sym2 V → ℝ, IsFracMatching G f ∧ fracValue G f = z} := by
    refine ⟨(G.edgeFinset.card : ℝ), ?_⟩
    rintro z ⟨f, hf, rfl⟩
    unfold fracValue
    rw [← nsmul_one, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun e he => ?_)
    have hx : ∃ v, v ∈ e := by
      induction e using Sym2.inductionOn with
      | hf v w => exact ⟨v, by simp⟩
    obtain ⟨v, hv⟩ := hx
    exact (Finset.single_le_sum (fun a ha => hf.1 a (Finset.mem_filter.mp ha).1)
      (Finset.mem_filter.mpr ⟨he, hv⟩)).trans (hf.2 v)
  have hLower : fracValue G w ≤ fracMatchingNumber G := by
    exact le_csSup hB ⟨w, hw, rfl⟩
  have hValue : fracValue G w = (G.edgeFinset.card : ℝ) / Δ := by
    simp [fracValue, w, nsmul_eq_mul, div_eq_mul_inv]
  rw [hValue] at hLower
  have he : 2 * (G.edgeFinset.card : ℝ) ≤ 2 * (Δ : ℝ) * fracMatchingNumber G := by
    calc
      2 * (G.edgeFinset.card : ℝ) = (2 * (Δ : ℝ)) * ((G.edgeFinset.card : ℝ) / Δ) := by
        field_simp [hd.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLower (by positivity)
  have hV : numNonisolated G ≤ 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    unfold numNonisolated
    have hc : (Finset.univ.filter (fun v => 0 < G.degree v)).card =
        ∑ v ∈ Finset.univ.filter (fun v => 0 < G.degree v), (1 : ℕ) := by simp
    rw [hc]
    calc
      (∑ v ∈ Finset.univ.filter (fun v => 0 < G.degree v), 1) ≤
          ∑ v ∈ Finset.univ.filter (fun v => 0 < G.degree v), G.degree v := by
        apply Finset.sum_le_sum
        intro v hv
        exact (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v, G.degree v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hv : (numNonisolated G : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast hV
  exact ⟨hv.trans he, (by linarith only [he, Nat.cast_nonneg (α := ℝ) G.edgeFinset.card])⟩


end OptimalLCA.Matching
