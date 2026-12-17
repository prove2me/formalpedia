-- Prove2me | solution 1 for YeGoel2026.tension_diff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:25:15.577415+00:00
-- url     : https://prove2.me/submissions/9c3126cc-14f4-4ed2-86c2-67e6e5d2858a

import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
import Mathlib
namespace YeGoel2026

theorem _root_.solution {n : ℕ} (x μ : Fin n → ℝ) (hx : Monotone x) (hμ : ∀ k, 0 < μ k)
    (j : Fin n) :
    cutTension x μ ((j : ℕ) + 1) - cutTension x μ j = μ j * seenMass x μ j * (wStep x μ j - x j) := by
  have hpos : 0 < seenMass x μ j := Finset.sum_pos (fun k _ => hμ k) ⟨j, by simp [seen]⟩
  have rhs : μ j * seenMass x μ j * (wStep x μ j - x j) =
      ∑ k, if |x j - x k| ≤ 1 then μ j * μ k * (x k - x j) else 0 := by
    have e1 : seenMass x μ j * ((∑ k ∈ seen x j, μ k * x k) / seenMass x μ j) = ∑ k ∈ seen x j, μ k * x k := by
      field_simp
    calc μ j * seenMass x μ j * (wStep x μ j - x j)
        = μ j * (seenMass x μ j * ((∑ k ∈ seen x j, μ k * x k) / seenMass x μ j)) - μ j * seenMass x μ j * x j := by
          simp only [wStep]; ring
      _ = μ j * (∑ k ∈ seen x j, μ k * x k) - μ j * seenMass x μ j * x j := by rw [e1]
      _ = _ := by
        simp only [seenMass, seen, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
  have hD : ∀ a b : Fin n,
      (if (a:ℕ) < (j:ℕ) + 1 ∧ (j:ℕ) + 1 ≤ (b:ℕ) ∧ |x a - x b| ≤ 1 then μ a * μ b * |x a - x b| else 0) -
      (if (a:ℕ) < (j:ℕ) ∧ (j:ℕ) ≤ (b:ℕ) ∧ |x a - x b| ≤ 1 then μ a * μ b * |x a - x b| else 0) =
      (if (a:ℕ) = j ∧ (j:ℕ) < b ∧ |x a - x b| ≤ 1 then μ a * μ b * |x a - x b| else 0) -
      (if (b:ℕ) = j ∧ (a:ℕ) < j ∧ |x a - x b| ≤ 1 then μ a * μ b * |x a - x b| else 0) := by
    intro a b
    by_cases hs : |x a - x b| ≤ 1
    · simp only [hs, and_true]
      split_ifs <;> first | (exfalso; omega) | ring
    · simp only [hs, and_false, if_false, sub_self]
  have L : cutTension x μ ((j:ℕ)+1) - cutTension x μ j = ∑ a : Fin n, ∑ b : Fin n,
      ((if (a:ℕ) = j ∧ (j:ℕ) < b ∧ |x a - x b| ≤ 1 then μ a * μ b * |x a - x b| else 0) -
      (if (b:ℕ) = j ∧ (a:ℕ) < j ∧ |x a - x b| ≤ 1 then μ a * μ b * |x a - x b| else 0)) := by
    unfold cutTension
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => hD a b
  rw [L, rhs]
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j (fun a _ ha => Finset.sum_eq_zero fun b _ => if_neg (fun h => ha (Fin.ext h.1)))
    (by simp)]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_eq_single j (fun b _ hb => if_neg (fun h => hb (Fin.ext h.1)))
    (by simp)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [abs_sub_comm (x k) (x j)]
  by_cases hs : |x j - x k| ≤ 1
  · rcases lt_trichotomy (k:ℕ) j with h | h | h
    · have hle : x k ≤ x j := hx (Fin.le_iff_val_le_val.mpr h.le)
      rw [if_neg (fun h' => absurd h'.2.1 (by omega)), if_pos ⟨rfl, h, hs⟩, if_pos hs,
        abs_of_nonneg (by linarith)]; ring
    · have hk : k = j := Fin.ext h
      subst hk; simp
    · have hle : x j ≤ x k := hx (Fin.le_iff_val_le_val.mpr h.le)
      rw [if_pos ⟨rfl, h, hs⟩, if_neg (fun h' => absurd h'.2.1 (by omega)), if_pos hs,
        abs_of_nonpos (by linarith)]; ring
  · simp [hs]

end YeGoel2026

