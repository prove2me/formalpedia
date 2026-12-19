-- Prove2me | solution 1 for AutobidInapprox.sbe_small_cap_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:27:35.119212+00:00
-- url     : https://prove2.me/submissions/f91fe083-c73b-49d5-bf9c-cbbd5683ac20

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_7d.hex_16.Thm_AutobidInapprox_exact_is_approx_equilibrium

noncomputable section
open Classical
open AutobidInapprox

namespace SBSU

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

end SBSU

open SBSU

theorem solution (ε M : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 1 ≤ M) (hMε : M * ε < 1) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := M, reserve := fun _ => 0, signal := fun _ _ => 0 }
    I.IsEquilibrium ![M, M] ![![1, 0], ![0, 1]] ∧
    I.revenue ![M, M] ![![1, 0], ![0, 1]] = M * ε ∧
    ∀ m x, I.IsEquilibrium m x → m = ![M, M] ∧ x = ![![1, 0], ![0, 1]] := by
  intro I
  change (PI ε M).IsEquilibrium ![M, M] ![![1, 0], ![0, 1]] ∧
    (PI ε M).revenue ![M, M] ![![1, 0], ![0, 1]] = M * ε ∧
    ∀ m x, (PI ε M).IsEquilibrium m x → m = ![M, M] ∧ x = ![![1, 0], ![0, 1]]
  have hV : (PI ε M).Valid := by
    refine ⟨?_, hM, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [PI] <;> linarith
    · intro j; simp [PI]
    · intro i j; simp [PI]
  have hNR : (PI ε M).NoReserve := ⟨fun _ => rfl, fun _ _ => rfl⟩
  have hMε0 : 0 ≤ M * ε := by positivity
  refine ⟨?_, ?_, fun m x heq => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [PI, hM]
    · intro i j; fin_cases i <;> fin_cases j <;> simp
    · intro i j hij
      refine ⟨?_, ?_⟩
      · intro i'
        fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases i' <;>
          simp [Instance.bid, PI] <;> nlinarith
      · fin_cases i <;> fin_cases j <;> simp [Instance.effReserve, Instance.bid, PI] <;> linarith
    · intro j
      refine ⟨?_, ?_⟩
      · fin_cases j <;> simp [Fin.sum_univ_two]
      · intro hlt; fin_cases j <;> simp [Fin.sum_univ_two] at hlt
    · intro i; fin_cases i <;> simp only [Fin.sum_univ_two, Instance.price, Instance.effReserve, hho] <;>
        simp [Instance.bid, PI] <;> nlinarith
    · intro i hi; fin_cases i <;> simp [PI] at hi
  · unfold Instance.revenue
    simp only [Fin.sum_univ_two, Instance.price, Instance.effReserve, hho]
    simp [Instance.bid, PI]
    linarith
  · have h := exact_is_approx_equilibrium (PI ε M) hV hNR 0 le_rfl m x heq
    have x10 := x10_zero ε M m x h
    obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
    have hs0 := hsum 0
    have hs1 := hsum 1
    simp only [Fin.sum_univ_two] at hs0 hs1
    have x00 : x 0 0 = 1 := by linarith
    have x01 : x 0 1 = 0 := by
      by_contra hne
      have hpos : 0 < x 0 1 := lt_of_le_of_ne (hx 0 1).1 (Ne.symm hne)
      have t := htop 0 1 hpos 1
      simp [Instance.bid, PI] at t
      have hm0 : m 0 ≤ M := (hm 0).2
      have hm1 : 1 ≤ m 1 := (hm 1).1
      nlinarith
    have x11 : x 1 1 = 1 := by linarith
    -- autobidder 0 must be at the cap
    have hm0 : m 0 = M := by
      by_contra hne
      have p0 := hpace 0 hne
      simp only [Fin.sum_univ_two, hho] at p0
      simp [Instance.bid, PI, x00, x01] at p0
      linarith
    -- autobidder 1 must be at the cap
    have hm1 : m 1 = M := by
      by_contra hne
      have p1 := hpace 1 hne
      simp only [Fin.sum_univ_two, hho] at p1
      simp [Instance.bid, PI, x10, x11, hm0] at p1
      rcases p1 with p1 | p1 <;> linarith
    refine ⟨?_, ?_⟩
    · funext i; fin_cases i <;> simp [hm0, hm1]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [x00, x01, x10, x11]
