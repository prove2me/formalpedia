-- Prove2me | solution 1 for AutobidInapprox.approx_equilibrium_poa_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:42:50.115888+00:00
-- url     : https://prove2.me/submissions/6d1a1842-6f5d-423c-89e9-50a156472542

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical
open AutobidInapprox

theorem solution (β ε : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε : 0 < ε) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x y : Fin 2 → Fin 2 → ℝ),
      I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧ IsAllocation y ∧
      I.welfare x = 1 + ε ∧ I.welfare y = 1 + (1 + ε) / (1 - β) := by
  set V := (1 + ε) / (1 - β) with hV
  set Mx := (1 + ε) / ε with hMx
  have h1b : 0 < 1 - β := by linarith
  have hVpos : 0 < V := div_pos (by linarith) h1b
  have hVb : (1 - β) * V = 1 + ε := by rw [hV]; field_simp
  have hMe : Mx * ε = 1 + ε := by rw [hMx]; field_simp
  have hM1 : 1 < Mx := by rw [hMx, lt_div_iff₀ hε]; linarith
  let I : Instance (Fin 2) (Fin 2) :=
    { val := ![![1, ε], ![0, V]], M := Mx, reserve := fun _ => 0, signal := fun _ _ => 0 }
  let m : Fin 2 → ℝ := ![Mx, 1]
  let x : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]
  let y : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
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
  have h01 : I.highestOther m 0 1 = V := by
    rw [hho]; simp [Instance.bid, m, I]; exact hVpos.le
  have h00 : I.highestOther m 0 0 = 0 := by
    rw [hho]; simp [Instance.bid, m, I]
  refine ⟨I, m, x, y, ⟨?_, hM1.le, fun _ => le_rfl, fun _ _ => le_rfl⟩,
    ⟨fun _ => rfl, fun _ _ => rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [I] <;> linarith
  · intro i; fin_cases i <;> simp [m, I] <;> linarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp [x]
  · intro i j hx i'
    fin_cases i <;> fin_cases j <;> simp [x] at hx <;> fin_cases i' <;>
      simp [Instance.bid, m, I, hMe]
    · nlinarith
    · nlinarith
    · nlinarith
    · linarith
  · intro j; fin_cases j <;> simp [x, Fin.sum_univ_two]
  · intro i
    fin_cases i
    · simp [Fin.sum_univ_two, x, h00, h01, I]; linarith
    · simp [Fin.sum_univ_two, x]
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · simp [Fin.sum_univ_two, x]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [y]
  · intro j; fin_cases j <;> simp [y, Fin.sum_univ_two]
  · simp [Instance.welfare, Fin.sum_univ_two, x, I]
  · simp [Instance.welfare, Fin.sum_univ_two, y, I]
