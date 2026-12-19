-- Prove2me | solution 1 for AutobidInapprox.seq_concat
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:58:13.931034+00:00
-- url     : https://prove2.me/submissions/e52cd4b9-eab5-4d6e-adba-1bd26d0e19b8

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

namespace SCC

theorem sum_Icc_shift (g : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, g t = ∑ s ∈ Finset.range n, g (s + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- Sum over the concatenation splits. -/
theorem sum_concat {α : Type} (T₁ T₂ : ℕ) (a b : ℕ → α) (G : α → ℝ) :
    ∑ t ∈ Finset.Icc 1 (T₁ + T₂), G (if t ≤ T₁ then a t else b (t - T₁)) =
      ∑ t ∈ Finset.Icc 1 T₁, G (a t) + ∑ t ∈ Finset.Icc 1 T₂, G (b t) := by
  rw [sum_Icc_shift, sum_Icc_shift, sum_Icc_shift, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    rw [if_pos (by omega)]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [if_neg (by omega)]
    congr 3; omega

/-- `(1/T) * A` times `T` is `A` when `T ≥ 1`. -/
theorem mul_avg (T : ℕ) (hT : 1 ≤ T) (A : ℝ) : (T : ℝ) * ((1 / (T : ℝ)) * A) = A := by
  have : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
  field_simp

end SCC

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T₁ T₂ : ℕ) (β : ℝ)
    (m₁ m₂ : ℕ → N → ℝ) (x₁ x₂ : ℕ → N → S → ℝ)
    (h₁ : I.IsSecondPriceSeq T₁ β m₁ x₁) (h₂ : I.IsSecondPriceSeq T₂ β m₂ x₂) :
    I.IsSecondPriceSeq (T₁ + T₂) β (fun t => if t ≤ T₁ then m₁ t else m₂ (t - T₁))
        (fun t => if t ≤ T₁ then x₁ t else x₂ (t - T₁)) ∧
      I.seqRevenue (T₁ + T₂) (fun t => if t ≤ T₁ then m₁ t else m₂ (t - T₁))
          (fun t => if t ≤ T₁ then x₁ t else x₂ (t - T₁)) =
        ((T₁ : ℝ) * I.seqRevenue T₁ m₁ x₁ + (T₂ : ℝ) * I.seqRevenue T₂ m₂ x₂) / ((T₁ + T₂ : ℕ) : ℝ) ∧
      I.seqWelfare (T₁ + T₂) (fun t => if t ≤ T₁ then x₁ t else x₂ (t - T₁)) =
        ((T₁ : ℝ) * I.seqWelfare T₁ x₁ + (T₂ : ℝ) * I.seqWelfare T₂ x₂) / ((T₁ + T₂ : ℕ) : ℝ) := by
  obtain ⟨hT₁, hA₁, hR₁⟩ := h₁
  obtain ⟨hT₂, hA₂, hR₂⟩ := h₂
  have hpos : ((T₁ + T₂ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show T₁ + T₂ ≠ 0 by omega)
  have hcast : ((T₁ + T₂ : ℕ) : ℝ) = (T₁ : ℝ) + T₂ := by push_cast; ring
  -- the paired sequence as one function, so `sum_concat` applies
  have key : ∀ G : (N → ℝ) × (N → S → ℝ) → ℝ,
      ∑ t ∈ Finset.Icc 1 (T₁ + T₂), G ((fun t => if t ≤ T₁ then m₁ t else m₂ (t - T₁)) t,
          (fun t => if t ≤ T₁ then x₁ t else x₂ (t - T₁)) t) =
        ∑ t ∈ Finset.Icc 1 T₁, G (m₁ t, x₁ t) + ∑ t ∈ Finset.Icc 1 T₂, G (m₂ t, x₂ t) := by
    intro G
    have := SCC.sum_concat T₁ T₂ (fun t => (m₁ t, x₁ t)) (fun t => (m₂ t, x₂ t)) G
    rw [← this]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : t ≤ T₁ <;> simp [h]
  refine ⟨⟨by omega, fun t ht => ?_, fun i => ?_⟩, ?_, ?_⟩
  · rw [Finset.mem_Icc] at ht
    by_cases h : t ≤ T₁
    · simp only [if_pos h]
      exact hA₁ t (Finset.mem_Icc.2 ⟨ht.1, h⟩)
    · simp only [if_neg h]
      exact hA₂ (t - T₁) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  · have e1 := key (fun p => ∑ j, p.2 i j * I.val i j)
    have e2 := key (fun p => ∑ j, p.2 i j * I.highestOther p.1 i j)
    simp only at e1 e2
    rw [e1, e2]
    set A₁ := ∑ t ∈ Finset.Icc 1 T₁, ∑ j, x₁ t i j * I.val i j
    set B₁ := ∑ t ∈ Finset.Icc 1 T₁, ∑ j, x₁ t i j * I.highestOther (m₁ t) i j
    set A₂ := ∑ t ∈ Finset.Icc 1 T₂, ∑ j, x₂ t i j * I.val i j
    set B₂ := ∑ t ∈ Finset.Icc 1 T₂, ∑ j, x₂ t i j * I.highestOther (m₂ t) i j
    have r1 := hR₁ i
    have r2 := hR₂ i
    have t1 : (T₁ : ℝ) ≥ 1 := by exact_mod_cast hT₁
    have t2 : (T₂ : ℝ) ≥ 1 := by exact_mod_cast hT₂
    have q1 : A₁ ≥ B₁ - β * T₁ := by
      have := mul_le_mul_of_nonneg_left r1 (show (0:ℝ) ≤ T₁ by linarith)
      rw [mul_sub, SCC.mul_avg T₁ hT₁, SCC.mul_avg T₁ hT₁] at this
      linarith
    have q2 : A₂ ≥ B₂ - β * T₂ := by
      have := mul_le_mul_of_nonneg_left r2 (show (0:ℝ) ≤ T₂ by linarith)
      rw [mul_sub, SCC.mul_avg T₂ hT₂, SCC.mul_avg T₂ hT₂] at this
      linarith
    rw [hcast]
    have hs : (0:ℝ) < T₁ + T₂ := by linarith
    have : (1 / ((T₁:ℝ) + T₂)) * (A₁ + A₂) - (1 / ((T₁:ℝ) + T₂)) * (B₁ + B₂) + β =
        (1 / ((T₁:ℝ) + T₂)) * ((A₁ - (B₁ - β * T₁)) + (A₂ - (B₂ - β * T₂))) := by
      field_simp; ring
    have hnn : 0 ≤ (1 / ((T₁:ℝ) + T₂)) * ((A₁ - (B₁ - β * T₁)) + (A₂ - (B₂ - β * T₂))) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  · unfold Instance.seqRevenue
    have e := key (fun p => ∑ i, ∑ j, p.2 i j * I.highestOther p.1 i j)
    simp only at e
    rw [e, SCC.mul_avg T₁ hT₁, SCC.mul_avg T₂ hT₂]
    field_simp
  · unfold Instance.seqWelfare
    have e := key (fun p => ∑ i, ∑ j, p.2 i j * I.val i j)
    simp only at e
    rw [e, SCC.mul_avg T₁ hT₁, SCC.mul_avg T₂ hT₂]
    field_simp
