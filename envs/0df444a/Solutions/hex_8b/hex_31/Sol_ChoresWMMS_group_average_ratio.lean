-- Prove2me | solution 1 for ChoresWMMS.group_average_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:28:00.316741+00:00
-- url     : https://prove2.me/submissions/ef60215b-2ca8-4591-9d7e-c92141ef5f9d

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [Fintype M] (I : ChoresWMMS.Instance N M)
    (hV : I.Valid) (f : N → M → ℝ) (S : Finset N) (hS : S.Nonempty) :
    (∃ a ∈ S, (∑ b ∈ S, ∑ e, I.v b e * f b e) / (∑ b ∈ S, I.w b) ≤
        (∑ e, I.v a e * f a e) / I.w a) ∧
    (∀ α : ℝ, (∀ a ∈ S, ∑ e, I.v a e * f a e ≤ α * I.w a) →
        ∑ b ∈ S, ∑ e, I.v b e * f b e ≤ α * ∑ b ∈ S, I.w b) := by
  set c : N → ℝ := fun a => ∑ e, I.v a e * f a e with hc
  have hWpos : 0 < ∑ b ∈ S, I.w b := Finset.sum_pos (fun b _ => hV.1 b) hS
  refine ⟨?_, ?_⟩
  · by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    set μ := (∑ b ∈ S, c b) / (∑ b ∈ S, I.w b) with hμ
    have hlt : ∀ a ∈ S, c a < μ * I.w a := by
      intro a ha
      have h1 := hcon a ha
      have hw := hV.1 a
      rwa [div_lt_iff₀ hw] at h1
    have hsum : ∑ b ∈ S, c b < ∑ b ∈ S, μ * I.w b := Finset.sum_lt_sum_of_nonempty hS hlt
    rw [← Finset.mul_sum, hμ, div_mul_cancel₀ _ hWpos.ne'] at hsum
    exact lt_irrefl _ hsum
  · intro α h
    calc ∑ b ∈ S, c b ≤ ∑ b ∈ S, α * I.w b := Finset.sum_le_sum h
      _ = α * ∑ b ∈ S, I.w b := by rw [Finset.mul_sum]
