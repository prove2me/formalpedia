-- Prove2me | solution 1 for AutobidInapprox.sbe_large_cap_revenue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:28:56.169605+00:00
-- url     : https://prove2.me/submissions/dcc7d8f5-4719-4366-a382-aa82beb1079c

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_7d.hex_16.Thm_AutobidInapprox_exact_is_approx_equilibrium

noncomputable section
open Classical
open AutobidInapprox

namespace SBLR

def PI (ε M : ℝ) : Instance (Fin 2) (Fin 2) :=
  { val := ![![1, ε], ![0, 1]], M := M, reserve := fun _ => 0, signal := fun _ _ => 0 }

theorem hho (ε M : ℝ) (m : Fin 2 → ℝ) (i j : Fin 2) :
    (PI ε M).highestOther m i j = max ((PI ε M).bid m (1 - i) j) 0 := by
  unfold Instance.highestOther
  fin_cases i
  · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
      ext a; fin_cases a <;> simp
    show Finset.fold max 0 (fun i' => (PI ε M).bid m i' j)
      (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
    rw [this, Finset.fold_singleton]; rfl
  · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
      ext a; fin_cases a <;> simp
    show Finset.fold max 0 (fun i' => (PI ε M).bid m i' j)
      (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
    rw [this, Finset.fold_singleton]; rfl

/-- In any 0-approximate equilibrium autobidder 1 gets no part of item 0. -/
theorem x10_zero (ε M : ℝ) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ)
    (h : (PI ε M).IsApproxEquilibrium 0 m x) : x 1 0 = 0 := by
  obtain ⟨hm, hx, htop, -, -, -⟩ := h
  by_contra hne
  have hpos : 0 < x 1 0 := lt_of_le_of_ne (hx 1 0).1 (Ne.symm hne)
  have := htop 1 0 hpos 0
  simp [Instance.bid, PI] at this
  linarith [(hm 0).1]

theorem alloc_large (ε M : ℝ) (hε : 0 < ε) (hMε : 1 < M * ε) (m : Fin 2 → ℝ)
    (x : Fin 2 → Fin 2 → ℝ) (h : (PI ε M).IsApproxEquilibrium 0 m x) :
    x 0 0 = 1 ∧ x 0 1 = 1 ∧ x 1 0 = 0 ∧ x 1 1 = 0 := by
  have x10 := x10_zero ε M m x h
  obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
  have hs0 := hsum 0
  have hs1 := hsum 1
  simp only [Fin.sum_univ_two] at hs0 hs1
  have x00 : x 0 0 = 1 := by linarith
  have x11 : x 1 1 = 0 := by
    by_contra hne
    have hpos : 0 < x 1 1 := lt_of_le_of_ne (hx 1 1).1 (Ne.symm hne)
    have r1 := hros 1
    simp only [Fin.sum_univ_two, hho] at r1
    simp [Instance.bid, PI, x10] at r1
    have hb1 : m 0 * ε ≤ 1 := by
      have h' : x 1 1 * max (m 0 * ε) 0 ≤ x 1 1 * 1 := by linarith
      have := le_of_mul_le_mul_left h' hpos
      linarith [le_max_left (m 0 * ε) 0]
    have hm0 : m 0 ≠ (PI ε M).M := by
      intro he
      change m 0 = M at he
      rw [he] at hb1
      linarith
    have p0 := hpace 0 hm0
    simp only [Fin.sum_univ_two, hho] at p0
    simp [Instance.bid, PI, x00] at p0
    by_cases h01 : x 0 1 = 0
    · simp [h01] at p0
      linarith
    · have hpos' : 0 < x 0 1 := lt_of_le_of_ne (hx 0 1).1 (Ne.symm h01)
      have t0 := htop 0 1 hpos' 1
      simp [Instance.bid, PI] at t0
      have hm1 : 0 ≤ m 1 := by linarith [(hm 1).1]
      rw [max_eq_left hm1] at p0
      have hx01 : x 0 1 < 1 := by linarith
      have hx01' : 0 ≤ x 0 1 := (hx 0 1).1
      nlinarith
  have x01 : x 0 1 = 1 := by linarith
  exact ⟨x00, x01, x10, x11⟩

theorem hprice (ε M : ℝ) (m : Fin 2 → ℝ) (i j : Fin 2) :
    (PI ε M).price m i j = max 0 (max ((PI ε M).bid m (1 - i) j) 0) := by
  unfold Instance.price Instance.effReserve
  rw [hho]
  simp [PI]

end SBLR

open SBLR

theorem solution (ε M : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 1 ≤ M) (hMε : 1 < M * ε) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := M, reserve := fun _ => 0, signal := fun _ _ => 0 }
    {r : ℝ | ∃ m x, I.IsEquilibrium m x ∧ r = I.revenue m x} = Set.Icc 1 (min (1 + ε) (M * ε)) := by
  intro I
  change {r : ℝ | ∃ m x, (PI ε M).IsEquilibrium m x ∧ r = (PI ε M).revenue m x} =
    Set.Icc 1 (min (1 + ε) (M * ε))
  have hV : (PI ε M).Valid := by
    refine ⟨?_, hM, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [PI] <;> linarith
    · intro j; simp [PI]
    · intro i j; simp [PI]
  have hNR : (PI ε M).NoReserve := ⟨fun _ => rfl, fun _ _ => rfl⟩
  ext r
  constructor
  · rintro ⟨m, x, heq, rfl⟩
    have h := exact_is_approx_equilibrium (PI ε M) hV hNR 0 le_rfl m x heq
    obtain ⟨x00, x01, x10, x11⟩ := alloc_large ε M hε hMε m x h
    obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
    have hm1 : 1 ≤ m 1 := (hm 1).1
    have hm0 : m 0 ≤ M := (hm 0).2
    have hrev : (PI ε M).revenue m x = m 1 := by
      unfold Instance.revenue
      simp only [Fin.sum_univ_two, hprice, x00, x01, x10, x11]
      simp [Instance.bid, PI]
      linarith
    have r0 := hros 0
    simp only [Fin.sum_univ_two, hho, x00, x01] at r0
    simp [Instance.bid, PI] at r0
    have t0 := htop 0 1 (by rw [x01]; norm_num) 1
    simp [Instance.bid, PI] at t0
    rw [hrev]
    refine ⟨hm1, le_min r0.1 ?_⟩
    nlinarith
  · rintro ⟨hr1, hr2⟩
    have hr2a : r ≤ 1 + ε := le_trans hr2 (min_le_left _ _)
    have hr2b : r ≤ M * ε := le_trans hr2 (min_le_right _ _)
    have hrM : r ≤ M := by nlinarith
    refine ⟨![M, r], fun i _ => if i = 0 then 1 else 0, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [PI, hM, hrM] <;> linarith
      · intro i j; fin_cases i <;> fin_cases j <;> simp
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij
        all_goals
          refine ⟨?_, ?_⟩
          · intro i'; fin_cases i' <;> simp [Instance.bid, PI] <;> nlinarith
          · simp [Instance.effReserve, Instance.bid, PI] <;> nlinarith
      · intro j
        refine ⟨?_, ?_⟩
        · fin_cases j <;> simp [Fin.sum_univ_two]
        · intro hlt; fin_cases j <;> simp [Fin.sum_univ_two] at hlt
      · intro i; fin_cases i <;> simp only [Fin.sum_univ_two, hprice] <;> simp [Instance.bid, PI] <;>
          exact ⟨hr2a, by linarith⟩
      · intro i hi; fin_cases i
        · simp [PI] at hi
        · simp only [Fin.sum_univ_two, hprice]; simp [Instance.bid, PI]
    · unfold Instance.revenue
      simp only [Fin.sum_univ_two, hprice]
      simp [Instance.bid, PI]
      linarith
