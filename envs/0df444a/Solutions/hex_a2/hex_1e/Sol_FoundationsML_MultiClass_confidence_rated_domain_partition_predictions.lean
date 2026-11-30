-- Prove2me | solution 1 for FoundationsML.MultiClass.confidence_rated_domain_partition_predictions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:08:07.322777+00:00
-- url     : https://prove2.me/submissions/38dcbda0-6b3c-49fe-9a38-ee7b92a97797

import Mathlib

open Finset in
theorem solution (m N : ℕ) (D y : Fin m → ℝ) (blk : Fin m → Fin N)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (Wp Wm : Fin N → ℝ)
    (hWp : ∀ j, Wp j = ∑ i ∈ univ.filter (fun i => blk i = j ∧ y i = 1), D i)
    (hWm : ∀ j, Wm j = ∑ i ∈ univ.filter (fun i => blk i = j ∧ y i = -1), D i)
    (hpos : ∀ j, 0 < Wp j ∧ 0 < Wm j) :
    (∀ c : Fin N → ℝ, ∑ i, D i * Real.exp (-(y i * c (blk i))) =
      ∑ j, (Wp j * Real.exp (-c j) + Wm j * Real.exp (c j))) ∧
    (∀ c : Fin N → ℝ, 2 * ∑ j, Real.sqrt (Wp j * Wm j) ≤ ∑ i, D i * Real.exp (-(y i * c (blk i)))) ∧
    ∑ i, D i * Real.exp (-(y i * (1 / 2 * Real.log (Wp (blk i) / Wm (blk i))))) =
      2 * ∑ j, Real.sqrt (Wp j * Wm j) := by
  -- Eq. (8)
  have h8 : ∀ c : Fin N → ℝ, ∑ i, D i * Real.exp (-(y i * c (blk i))) =
      ∑ j, (Wp j * Real.exp (-c j) + Wm j * Real.exp (c j)) := by
    intro c
    rw [← sum_fiberwise univ blk (fun i => D i * Real.exp (-(y i * c (blk i))))]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_filter_add_sum_filter_not _ (fun i => y i = 1)]
    rw [hWp j, hWm j, sum_mul, sum_mul, filter_filter]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      simp only [mem_filter, mem_univ, true_and] at hi
      rw [hi.1, hi.2]; ring_nf
    · have hset : (univ.filter (fun i => blk i = j)).filter (fun i => ¬ y i = 1) =
          univ.filter (fun i => blk i = j ∧ y i = -1) := by
        ext i
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, (hy i).resolve_left h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; norm_num⟩
      rw [hset]
      refine sum_congr rfl fun i hi => ?_
      simp only [mem_filter, mem_univ, true_and] at hi
      rw [hi.1, hi.2]; ring_nf
  -- AM-GM per block
  have hblock : ∀ j (cj : ℝ), 2 * Real.sqrt (Wp j * Wm j) ≤
      Wp j * Real.exp (-cj) + Wm j * Real.exp cj := by
    intro j cj
    obtain ⟨h1, h2⟩ := hpos j
    set p := Real.sqrt (Wp j) with hp
    set q := Real.sqrt (Wm j) with hq
    have hp2 : p ^ 2 = Wp j := Real.sq_sqrt h1.le
    have hq2 : q ^ 2 = Wm j := Real.sq_sqrt h2.le
    have hpq : Real.sqrt (Wp j * Wm j) = p * q := Real.sqrt_mul h1.le _
    set s := Real.exp cj with hs
    have hspos : 0 < s := Real.exp_pos _
    have hinv : Real.exp (-cj) = s⁻¹ := by rw [hs, Real.exp_neg]
    rw [hpq, hinv, ← hp2, ← hq2]
    have : 0 ≤ (p - q * s) ^ 2 / s := div_nonneg (sq_nonneg _) hspos.le
    have e : (p - q * s) ^ 2 / s = p ^ 2 * s⁻¹ + q ^ 2 * s - 2 * (p * q) := by
      field_simp; ring
    linarith
  refine ⟨h8, fun c => ?_, ?_⟩
  · rw [h8 c, mul_sum]
    exact sum_le_sum fun j _ => hblock j (c j)
  · have hc := h8 (fun j => 1 / 2 * Real.log (Wp j / Wm j))
    rw [hc, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨h1, h2⟩ := hpos j
    have hs : Real.exp (1 / 2 * Real.log (Wp j / Wm j)) = Real.sqrt (Wp j / Wm j) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos h1 h2)]; ring_nf
    have hs' : Real.exp (-(1 / 2 * Real.log (Wp j / Wm j))) = Real.sqrt (Wm j / Wp j) := by
      rw [Real.exp_neg, hs, ← Real.sqrt_inv, inv_div]
    rw [hs, hs', Real.sqrt_div' _ h2.le, Real.sqrt_div' _ h1.le, Real.sqrt_mul h1.le]
    have hp0 : 0 < Real.sqrt (Wp j) := Real.sqrt_pos.2 h1
    have hq0 : 0 < Real.sqrt (Wm j) := Real.sqrt_pos.2 h2
    have e1 : Wp j * (Real.sqrt (Wm j) / Real.sqrt (Wp j)) = Real.sqrt (Wp j) * Real.sqrt (Wm j) := by
      rw [mul_div_assoc', div_eq_iff hp0.ne']; nth_rewrite 1 [← Real.mul_self_sqrt h1.le]; ring
    have e2 : Wm j * (Real.sqrt (Wp j) / Real.sqrt (Wm j)) = Real.sqrt (Wp j) * Real.sqrt (Wm j) := by
      rw [mul_div_assoc', div_eq_iff hq0.ne']; nth_rewrite 1 [← Real.mul_self_sqrt h2.le]; ring
    rw [e1, e2]; ring
