-- Prove2me | solution 1 for AutobidInapprox.sbe_large_cap_approx_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:33:01.227697+00:00
-- url     : https://prove2.me/submissions/5cad0c89-149a-4ce3-9de4-1b74bb5e9d64

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

namespace SBLS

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

end SBLS

open SBLS

theorem solution (ε M β : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 1 ≤ M)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hMε : (1 - β) * (M * ε) ≤ 1) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := M, reserve := fun _ => 0, signal := fun _ _ => 0 }
    I.IsApproxEquilibrium β ![M, M] ![![1, 0], ![0, 1]] ∧ I.welfare ![![1, 0], ![0, 1]] = 2 := by
  intro I
  change (PI ε M).IsApproxEquilibrium β ![M, M] ![![1, 0], ![0, 1]] ∧
    (PI ε M).welfare ![![1, 0], ![0, 1]] = 2
  have h1β : 0 < 1 - β := by linarith
  have hMε0 : 0 ≤ M * ε := by positivity
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp [PI, hM]
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro i j hij i'
    fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases i' <;>
      simp [Instance.bid, PI] <;> nlinarith
  · intro j; fin_cases j <;> simp [Fin.sum_univ_two]
  · intro i; fin_cases i <;> simp only [Fin.sum_univ_two, hho] <;> simp [Instance.bid, PI, max_eq_left hMε0] <;>
      nlinarith
  · intro i hi; fin_cases i <;> simp [PI] at hi
  · simp [Instance.welfare, Fin.sum_univ_two, PI]
    norm_num
