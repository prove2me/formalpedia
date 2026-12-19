-- Prove2me | solution 1 for AutobidInapprox.sbe_large_cap_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:31:36.935803+00:00
-- url     : https://prove2.me/submissions/0c820c74-98e3-4a7d-ba90-e41ee9ae977b

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

namespace SBLA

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

end SBLA

open SBLA

theorem solution (ε M β : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hMε : 1 < (1 - β) * (M * ε)) (hβε : 1 + β ≤ (1 + ε) * (1 - β) ^ 2) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := M, reserve := fun _ => 0, signal := fun _ _ => 0 }
    ∀ m x, I.IsApproxEquilibrium β m x → I.welfare x = 1 + ε := by
  intro I m x h
  change (PI ε M).IsApproxEquilibrium β m x at h
  show (PI ε M).welfare x = 1 + ε
  obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
  have hM : (PI ε M).M = M := rfl
  have h1β : 0 < 1 - β := by linarith
  -- bidder 1 never wins item 0
  have x10 : x 1 0 = 0 := by
    by_contra hne
    have hpos : 0 < x 1 0 := lt_of_le_of_ne (hx 1 0).1 (Ne.symm hne)
    have := htop 1 0 hpos 0
    simp [Instance.bid, PI] at this
    nlinarith [(hm 0).1]
  have hs0 := hsum 0
  have hs1 := hsum 1
  simp only [Fin.sum_univ_two] at hs0 hs1
  have x00 : x 0 0 = 1 := by linarith
  have x11 : x 1 1 = 0 := by
    by_contra hne
    have hpos : 0 < x 1 1 := lt_of_le_of_ne (hx 1 1).1 (Ne.symm hne)
    -- approximate RoS of bidder 1
    have r1 := hros 1
    simp only [Fin.sum_univ_two, hho] at r1
    simp [Instance.bid, PI, x10] at r1
    have hb1 : (1 - β) * (m 0 * ε) ≤ 1 := by
      have h' : x 1 1 * ((1 - β) * max (m 0 * ε) 0) ≤ x 1 1 * 1 := by nlinarith
      have := le_of_mul_le_mul_left h' hpos
      nlinarith [le_max_left (m 0 * ε) 0]
    -- bidder 0 is not at the cap
    have hm0 : m 0 ≠ (PI ε M).M := by
      intro he
      rw [hM] at he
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
      -- m 1 ≤ 1/(1-β)^2
      have hm1b : (1 - β) ^ 2 * m 1 ≤ 1 := by nlinarith
      have hx01 : x 0 1 < 1 := by linarith
      -- 1 + x01 ε ≤ (1+β) x01 m1 ≤ (1+β) x01 / (1-β)^2 ≤ (1+ε) x01
      have key : (1 - β) ^ 2 * (1 + x 0 1 * ε) ≤ (1 + β) * x 0 1 := by
        have := mul_le_mul_of_nonneg_left p0 (sq_nonneg (1 - β))
        have h2 : (1 - β) ^ 2 * ((1 + β) * (x 0 1 * m 1)) ≤ (1 + β) * x 0 1 := by
          have : (1 - β) ^ 2 * ((1 + β) * (x 0 1 * m 1)) = (1 + β) * x 0 1 * ((1 - β) ^ 2 * m 1) := by
            ring
          rw [this]
          have : 0 ≤ (1 + β) * x 0 1 := by positivity
          nlinarith
        linarith
      have hsq : 0 < (1 - β) ^ 2 := by positivity
      nlinarith
  have x01 : x 0 1 = 1 := by linarith
  simp [Instance.welfare, Fin.sum_univ_two, PI, x00, x01, x10, x11]
