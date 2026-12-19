-- Prove2me | solution 1 for ChoresWMMS.pointwise_price_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:20:59.819342+00:00
-- url     : https://prove2.me/submissions/60697818-6e1e-4405-b076-7aca21c66236

import Theorems.hex_d0.hex_88.Thm_ChoresWMMS_capped_price_packing
import Theorems.hex_6d.hex_b6.Thm_ChoresWMMS_upper_tail_capped_sum

open Finset ChoresWMMS

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Fintype M]
    (w : N → ℝ) (hw : ∀ i, 0 < w i) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (ρ : ℝ) (hρ : 1 < ρ) (lam : N → ℝ) (p : M → ℝ) (hp : ∀ h, 0 ≤ p h)
    (hdual : ∀ i h, c i h ≤ ρ * w i → p h ≤ lam i * c i h)
    (t u Ω : ℝ) (hu : 0 < u) (hΩ : ∀ j, lam j ≤ t → w j ≤ Ω)
    (a : N) (ha : lam a ≤ u) (haΩ : Ω ≤ w a) :
    ∑ h, max (p h - u * Ω) 0 - ∑ h, max (p h - ρ * u * w a) 0
        + u * Ω * ((univ.filter (fun h => u * Ω < p h)).card : ℝ)
      ≤ u * ∑ j ∈ univ.filter (fun j => t < lam j), w j := by
  have hstrict : u * Ω < ρ * u * w a := by
    have h1 : u * Ω ≤ u * w a := mul_le_mul_of_nonneg_left haΩ hu.le
    have h0 := mul_pos hu (hw a)
    have h2 : u * w a < ρ * (u * w a) := by nlinarith
    have h3 : ρ * u * w a = ρ * (u * w a) := by ring
    linarith
  have hle : u * Ω ≤ ρ * u * w a := hstrict.le
  rw [← upper_tail_capped_sum p (u * Ω) (ρ * u * w a) hle]
  obtain ⟨B, hB⟩ := capped_price_packing w c hc hpack ρ lam p hdual u hu a ha
  set z : M → ℝ := fun h => min (p h) (ρ * u * w a) with hz
  have hz0 : ∀ h, 0 ≤ z h := fun h => le_min (hp h) (by have := mul_pos hu (hw a); nlinarith)
  have hzbig : ∀ h, u * Ω < p h → u * Ω < z h := by
    intro h hh
    exact lt_min hh hstrict
  set S := univ.filter (fun h => u * Ω < p h) with hS
  set T := univ.filter (fun j => t < lam j) with hT
  show ∑ h ∈ S, z h ≤ u * ∑ j ∈ T, w j
  rw [← Finset.sum_fiberwise S B z, Finset.mul_sum]
  have hfib : ∀ j, ∑ h ∈ S with B h = j, z h ≤ if j ∈ T then u * w j else 0 := by
    intro j
    have hsub : ∑ h ∈ S with B h = j, z h ≤ ∑ h ∈ univ.filter (fun h => B h = j), z h := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢; exact hh.2
      · intro h _ _; exact hz0 h
    have hbin := hB j
    split_ifs with hj
    · exact hsub.trans hbin
    · have hempty : ∀ h ∈ S, B h ≠ j := by
        intro h hh hBh
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hh
        have h1 : z h ≤ ∑ h ∈ univ.filter (fun h => B h = j), z h :=
          Finset.single_le_sum (f := z) (fun h _ => hz0 h)
            (by simp [hBh])
        have h2 := hzbig h hh
        have h3 : u * Ω < u * w j := by linarith
        have h4 : Ω < w j := lt_of_mul_lt_mul_left h3 hu.le
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        have := hΩ j hj
        linarith
      rw [Finset.sum_filter]
      apply le_of_eq
      refine Finset.sum_eq_zero fun h hh => ?_
      rw [if_neg (hempty h hh)]
  calc ∑ j, ∑ h ∈ S with B h = j, z h ≤ ∑ j, (if j ∈ T then u * w j else 0) :=
        Finset.sum_le_sum fun j _ => hfib j
    _ = ∑ j ∈ T, u * w j := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
