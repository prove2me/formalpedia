-- Prove2me | solution 1 for AutobidInapprox.approx_poa_multiplier_spread_capped_surplus_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:13:51.582249+00:00
-- url     : https://prove2.me/submissions/0e5d6926-e3e0-449f-a06f-17a557f804a9

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M κ β : ℝ) (hκ1 : 1 ≤ κ) (hκM : κ ≤ M) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x y : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧ (∀ i i', m i ≤ κ * m i') ∧
      IsAllocation y ∧ I.welfare x = (1 - β) * κ ∧ I.welfare y = (2 - β) * κ - (1 - β) ∧
      κ * I.welfare y + (κ - 1 + β) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) =
        (2 * κ - 1 + β) * I.welfare x + β * (κ - 1 + β) * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  have hM : 1 ≤ κ := hκ1
  have hMM : 1 ≤ M := le_trans hκ1 hκM
  have h1b : 0 < 1 - β := by linarith
  have hM1 : 0 ≤ κ - 1 := by linarith
  let I : Instance (Fin 2) (Fin 2) :=
    { val := ![![1 - β, (1 - β) * (κ - 1)], ![κ, 0]], M := M, reserve := fun _ => 0,
      signal := fun _ _ => 0 }
  let m : Fin 2 → ℝ := ![κ, 1]
  let x : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]
  let y : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
  have hho : ∀ i j, I.highestOther m i j = max (I.bid m (1 - i) j) 0 := by
    intro i j
    unfold Instance.highestOther
    fin_cases i
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
      rw [this, Finset.fold_singleton]; rfl
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
      rw [this, Finset.fold_singleton]; rfl
  have h00 : I.highestOther m 0 0 = κ := by
    rw [hho]; simp [Instance.bid, m, I]; linarith
  have h01 : I.highestOther m 0 1 = 0 := by
    rw [hho]; simp [Instance.bid, m, I]
  have hWx : I.welfare x = (1 - β) * κ := by
    simp [Instance.welfare, Fin.sum_univ_two, x, I]; ring
  have hWy : I.welfare y = (2 - β) * κ - (1 - β) := by
    simp [Instance.welfare, Fin.sum_univ_two, y, I]; ring
  have hkey : κ * I.welfare y + (κ - 1 + β) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) =
      (2 * κ - 1 + β) * I.welfare x + β * (κ - 1 + β) * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
    rw [hWx, hWy]
    simp only [Fin.sum_univ_two, h00, h01]
    simp [x, m, I]
    split_ifs with hk
    · subst hk; ring
    · ring
  refine ⟨I, m, x, y, rfl, ⟨?_, hMM, fun _ => le_rfl, fun _ _ => le_rfl⟩,
    ⟨fun _ => rfl, fun _ _ => rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [I] <;> nlinarith
  · intro i; fin_cases i <;> simp [m, I] <;> (try constructor) <;> linarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp [x]
  · intro i j hx i'
    fin_cases i <;> fin_cases j <;> simp [x] at hx <;> fin_cases i' <;>
      simp [Instance.bid, m, I] <;>
      (first | nlinarith | (have hp : 0 ≤ κ * ((1 - β) * (κ - 1)) := by positivity
                            have hq : 0 ≤ κ * (1 - β) := by positivity
                            nlinarith))
  · intro j; fin_cases j <;> simp [x, Fin.sum_univ_two]
  · intro i
    fin_cases i
    · simp [Fin.sum_univ_two, x, h00, h01, I]; nlinarith
    · simp [Fin.sum_univ_two, x]
  · intro i _
    fin_cases i
    · simp [Fin.sum_univ_two, x, h00, h01, I]; nlinarith
    · simp [Fin.sum_univ_two, x]
  · intro i i'; fin_cases i <;> fin_cases i' <;> simp [m] <;> nlinarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp [y]
  · intro j; fin_cases j <;> simp [y, Fin.sum_univ_two]
  · exact hWx
  · exact hWy
  · exact hkey
