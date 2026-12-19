-- Prove2me | solution 1 for AutobidInapprox.signal_opt_le_revenue_cap_capped_surplus_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:49:56.008491+00:00
-- url     : https://prove2.me/submissions/91874431-9db9-4f87-bb5c-11f1ddb0351e

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M γ : ℝ) (hM : 1 ≤ M) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ (∀ j, I.reserve j = 0) ∧ I.GammaSignals γ ∧ I.IsEquilibrium m x ∧
      (∀ j, ∑ i, x i j = 1) ∧ I.welfare x = M - γ ∧ I.revenue m x = M - γ ∧
      I.optAllocWelfare = 2 * M - 1 - γ * M ∧
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = 0 ∧
      (I.M - γ) * I.optAllocWelfare =
        (2 * I.M - 1 - γ * I.M) * I.revenue m x + I.M * (1 - γ) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  have h1g : 0 < 1 - γ := by linarith
  have hM1 : 0 ≤ M - 1 := by linarith
  let I : Instance (Fin 2) (Fin 2) :=
    { val := ![![1 - γ, M - 1], ![M * (1 - γ), 0]], M := M, reserve := fun _ => 0,
      signal := ![![γ * (1 - γ), γ * (M - 1)], ![γ * (M * (1 - γ)), 0]] }
  have hII : I.M = M := rfl
  have hho : ∀ (mm : Fin 2 → ℝ) i j, I.highestOther mm i j = max (I.bid mm (1 - i) j) 0 := by
    intro mm i j
    unfold Instance.highestOther
    fin_cases i
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0
          = {1} := by ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid mm i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
      rw [this, Finset.fold_singleton]; rfl
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1
          = {0} := by ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid mm i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
      rw [this, Finset.fold_singleton]; rfl
  let m : Fin 2 → ℝ := ![M, 1]
  let x : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]
  have b00 : I.bid m 0 0 = M * (1 - γ) := by simp [Instance.bid, m, I]
  have b01 : I.bid m 0 1 = M * (M - 1) := by simp [Instance.bid, m, I]
  have b10 : I.bid m 1 0 = M * (1 - γ) := by simp [Instance.bid, m, I]
  have b11 : I.bid m 1 1 = 0 := by simp [Instance.bid, m, I]
  have hr0 : 0 ≤ γ * (1 - γ) := by positivity
  have hr1 : 0 ≤ γ * (M - 1) := by positivity
  have e00 : I.effReserve 0 0 = γ * (1 - γ) := by
    simp only [Instance.effReserve, I]; simp; exact hr0
  have e01 : I.effReserve 0 1 = γ * (M - 1) := by
    simp only [Instance.effReserve, I]; simp; exact hr1
  have hγM0 : γ * (1 - γ) ≤ M * (1 - γ) := by nlinarith
  have hγM1 : γ * (M - 1) ≤ M * (M - 1) := by nlinarith
  have p00 : I.price m 0 0 = M * (1 - γ) := by
    unfold Instance.price
    rw [e00, hho, show (1 : Fin 2) - 0 = 1 from rfl, b10,
      max_eq_left (show (0 : ℝ) ≤ M * (1 - γ) by positivity), max_eq_right hγM0]
  have p01 : I.price m 0 1 = γ * (M - 1) := by
    unfold Instance.price
    rw [e01, hho, show (1 : Fin 2) - 0 = 1 from rfl, b11, max_self, max_eq_left hr1]
  have hsumx : ∀ j, ∑ i, x i j = 1 := fun j => by fin_cases j <;> simp [x, Fin.sum_univ_two]
  have hxr : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [x]
  have hW : I.welfare x = M - γ := by
    simp [Instance.welfare, Fin.sum_univ_two, x, I]
  have hO : I.optAllocWelfare = 2 * M - 1 - γ * M := by
    have hbd : ∀ y : Fin 2 → Fin 2 → ℝ, IsAllocation y → I.welfare y ≤ 2 * M - 1 - γ * M := by
      intro y hy
      obtain ⟨hy01, hy1⟩ := hy
      have h0 := hy1 0; have h1 := hy1 1
      simp only [Fin.sum_univ_two] at h0 h1
      simp only [Instance.welfare, Fin.sum_univ_two, I]
      simp
      have hA : y 0 0 * (1 - γ) ≤ y 0 0 * (M * (1 - γ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (hy01 0 0).1
      nlinarith [(hy01 0 1).1, (hy01 1 0).1, (hy01 0 0).1, (hy01 1 1).1]
    apply le_antisymm
    · apply csSup_le
      · exact ⟨_, ⟨x, ⟨hxr, hsumx⟩, rfl⟩⟩
      · rintro w ⟨y, hy, rfl⟩; exact hbd y hy
    · apply le_csSup
      · exact ⟨2 * M - 1 - γ * M, by rintro w ⟨y, hy, rfl⟩; exact hbd y hy⟩
      · refine ⟨![![0, 1], ![1, 0]], ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp,
          fun j => by fin_cases j <;> simp [Fin.sum_univ_two]⟩, ?_⟩
        simp [Instance.welfare, Fin.sum_univ_two, I]; ring
  have hcs : ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = 0 := by
    simp only [Fin.sum_univ_two, p00, p01]
    simp [x, m, I]
    ring
  have hR : I.revenue m x = M - γ := by
    simp only [Instance.revenue, Fin.sum_univ_two, p00, p01]
    simp [x]
    ring
  refine ⟨I, m, x, rfl, ⟨?_, hM, fun _ => le_rfl, ?_⟩, fun _ => rfl, ?_,
    ⟨?_, hxr, ?_, fun j => ⟨(hsumx j).le, fun h => ?_⟩, ?_, ?_⟩, hsumx, hW, hR, hO, hcs, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [I] <;> nlinarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp [I] <;> positivity
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [I] <;> (try constructor) <;> nlinarith
  · intro i; fin_cases i <;> simp [m, hII, hM]
  · intro i j hpos
    fin_cases i
    · fin_cases j
      · refine ⟨fun i' => ?_, by show I.effReserve 0 0 ≤ I.bid m 0 0; rw [e00, b00]; exact hγM0⟩
        fin_cases i'
        · exact le_rfl
        · show I.bid m 1 0 ≤ I.bid m 0 0; rw [b10, b00]
      · refine ⟨fun i' => ?_, by show I.effReserve 0 1 ≤ I.bid m 0 1; rw [e01, b01]; exact hγM1⟩
        fin_cases i'
        · exact le_rfl
        · show I.bid m 1 1 ≤ I.bid m 0 1; rw [b11, b01]; positivity
    · fin_cases j <;> simp [x] at hpos
  · rw [hsumx j] at h; exact absurd h (lt_irrefl _)
  · intro i
    fin_cases i
    · show ∑ j, x 0 j * I.price m 0 j ≤ ∑ j, x 0 j * I.val 0 j
      simp only [Fin.sum_univ_two, p00, p01]
      simp [x, I]; nlinarith
    · simp [x, Fin.sum_univ_two]
  · intro i hi
    fin_cases i
    · exact absurd (by simp [m, hII]) hi
    · simp [x, Fin.sum_univ_two]
  · rw [hR, hO, hcs, hII]; ring
