-- Prove2me | solution 1 for ChoresWMMS.heavy_items_heavy_bins
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:14:04.767231+00:00
-- url     : https://prove2.me/submissions/9e671816-d8e2-4c1f-bbbe-2dfc124e2b6a

import Mathlib

open Finset

theorem solution {H B : Type} [Fintype H] [Fintype B] [DecidableEq B]
    (σ : H → B) (p : H → ℝ) (w : B → ℝ) (u ρ ωt ωu : ℝ)
    (hu : 0 < u) (hρ : 1 < ρ) (hωu : 0 < ωu) (hωt : ωt ≤ ωu) (hp : ∀ h, 0 ≤ p h)
    (hpack : ∀ j, ∑ h ∈ univ.filter (fun h => σ h = j), min (p h) (ρ * u * ωu) ≤ u * w j) :
    ∑ h ∈ univ.filter (fun h => u * ωt < p h), min (p h) (ρ * u * ωu) ≤
      u * ∑ j ∈ univ.filter (fun j => ωt < w j), w j := by
  set z : H → ℝ := fun h => min (p h) (ρ * u * ωu) with hzdef
  have hz0 : ∀ h, 0 ≤ z h := fun h => le_min (hp h) (by positivity)
  -- capped sizes of selected items exceed u ωt
  have hbig : ∀ h, u * ωt < p h → u * ωt < z h := by
    intro h hh
    have : u * ωt < ρ * u * ωu := by
      have h1 : u * ωt ≤ u * ωu := mul_le_mul_of_nonneg_left hωt hu.le
      have h2 : u * ωu < ρ * u * ωu := by nlinarith [mul_pos hu hωu]
      linarith
    exact lt_min hh this
  -- such items sit only in bins with w_j > ωt
  have hbin : ∀ h, u * ωt < p h → ωt < w (σ h) := by
    intro h hh
    by_contra hc
    push Not at hc
    have hle : z h ≤ ∑ h' ∈ univ.filter (fun h' => σ h' = σ h), z h' :=
      single_le_sum (f := z) (fun i _ => hz0 i) (by simp)
    have := hpack (σ h)
    have h3 : u * w (σ h) ≤ u * ωt := mul_le_mul_of_nonneg_left hc hu.le
    have := hbig h hh
    linarith
  calc ∑ h ∈ univ.filter (fun h => u * ωt < p h), z h
      ≤ ∑ h ∈ univ.filter (fun h => ωt < w (σ h)), z h := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro h hh; simp only [mem_filter, mem_univ, true_and] at hh ⊢; exact hbin h hh
        · intro i _ _; exact hz0 i
    _ = ∑ j ∈ univ.filter (fun j => ωt < w j),
          ∑ h ∈ univ.filter (fun h => σ h = j), z h := by
        rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun h => ωt < w (σ h)))
          (t := univ.filter (fun j => ωt < w j)) (g := σ)
          (fun h hh => by simp only [mem_filter, mem_univ, true_and] at hh ⊢; exact hh)]
        refine sum_congr rfl (fun j hj => ?_)
        simp only [mem_filter, mem_univ, true_and] at hj
        congr 1
        ext h
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun hh => hh.2
        · intro hh; exact ⟨hh ▸ hj, hh⟩
    _ ≤ ∑ j ∈ univ.filter (fun j => ωt < w j), u * w j := sum_le_sum (fun j _ => hpack j)
    _ = u * ∑ j ∈ univ.filter (fun j => ωt < w j), w j := by rw [mul_sum]
