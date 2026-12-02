-- Prove2me | solution 1 for HZTractability.lemma_B_1
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:53:38.147915+00:00
-- url     : https://prove2.me/submissions/6593eb9d-2d67-4a58-b3cd-3d1f559364b1

import Mathlib
import Definitions.hex_c4.hex_32.Def_HZTractability_IsNormAddEq
import Definitions.hex_c0.hex_30.Def_HZTractability_IsOptDual

namespace HZTractability.Dev.B1

open HZTractability

/-- Counterexample to the last conjunct of lemma_B_1: with `S = ∅` and `pr = -1`, the
expenditure bound `0 ≤ 2 * M * ε * pr / s` fails. -/
theorem counterexample :
    ∃ (u : Unit → Unit → ℝ), (∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) ∧ ∃ (ε : ℝ), 0 ≤ ε ∧
      ∃ (x : Unit → Unit → ℝ) (p : Unit → ℝ), IsNormAddEq u ε x p ∧
      ∃ (P : Finset Unit) (S : Finset Unit) (β μ s pr : ℝ),
      (∀ i ∈ P, ∀ i' ∈ P, u i = u i') ∧ (∀ i ∈ P, IsOptDual u p i β μ) ∧
      (∀ j ∈ S, p j = pr) ∧ 0 < s ∧ (∀ i ∈ P, ∀ j ∈ S, β * p j + μ - u i j = s) ∧
      ¬ (∑ i ∈ P, ∑ j ∈ S, p j * x i j ≤ 2 * P.card * ε * pr / s) := by
  refine ⟨fun _ _ => 0, fun _ _ => ⟨le_refl _, zero_le_one⟩, 1, zero_le_one,
    fun _ _ => 1, fun _ => 0, ?_, Finset.univ, ∅, 0, 0, 1, -1, ?_, ?_, ?_, one_pos, ?_, ?_⟩
  · refine ⟨fun _ _ => zero_le_one, fun _ => le_refl _, ⟨(), rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro i; simp
    · intro j; simp
    · intro i; simp
    · intro i y hy; simp
  · intros; rfl
  · intro i _
    refine ⟨le_refl _, fun j => by simp, ?_, ?_⟩
    · exact ⟨fun _ => 1, ⟨fun _ => zero_le_one, by simp, by simp⟩, by simp⟩
    · intro y hy; simp
  · simp
  · simp
  · simp



end HZTractability.Dev.B1

open HZTractability in
theorem solution : ¬ (∀ {B G : Type} [Fintype B] [Fintype G] (u : B → G → ℝ)
    (hu : ∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) (ε : ℝ) (hε : 0 ≤ ε) (x : B → G → ℝ) (p : G → ℝ)
    (heq : IsNormAddEq u ε x p) ,
(∀ (i : B) (β μ : ℝ), IsOptDual u p i β μ →
      (0 ≤ β ∧ β ≤ 1 ∧ 0 ≤ μ ∧ μ ≤ 1) ∧
      ∑ j, (β * p j + μ - u i j) * x i j =
        (β + μ) - ∑ j, u i j * x i j + β * (∑ j, p j * x i j - 1) ∧
      ∑ j, (β * p j + μ - u i j) * x i j ≤ 2 * ε ∧
      (0 < β →
        (∑ j, if u i j = 0 then p j * x i j else 0) ≤ 2 * ε / β ∧
        1 - ε / β ≤ (∑ j, if 0 < u i j then p j * x i j else 0) ∧
        (∑ j, if 0 < u i j then p j * x i j else 0) ≤ 1 + ε) ∧
      (0 < μ → (∑ j, if u i j = 0 then x i j else 0) ≤ 2 * ε / μ)) ∧
    ∀ (P : Finset B) (S : Finset G) (β μ s pr : ℝ),
      (∀ i ∈ P, ∀ i' ∈ P, u i = u i') → (∀ i ∈ P, IsOptDual u p i β μ) →
      (∀ j ∈ S, p j = pr) → 0 < s → (∀ i ∈ P, ∀ j ∈ S, β * p j + μ - u i j = s) →
      ∑ i ∈ P, ∑ j ∈ S, x i j ≤ 2 * P.card * ε / s ∧
      ∑ i ∈ P, ∑ j ∈ S, p j * x i j ≤ 2 * P.card * ε * pr / s) := by
  intro h
  obtain ⟨u, hu, ε, hε, x, p, heq, P, S, β, μ, s, pr, h1, h2, h3, h4, h5, hn⟩ := HZTractability.Dev.B1.counterexample
  exact hn ((h u hu ε hε x p heq).2 P S β μ s pr h1 h2 h3 h4 h5).2
