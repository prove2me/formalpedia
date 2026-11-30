-- Prove2me | solution 1 for WagerFairDiv.correspondence
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T00:09:59.728862+00:00
-- url     : https://prove2.me/submissions/1c12de6d-d4ae-46af-9caa-0e91fa1f2c85

import Mathlib
import Definitions.hex_59.hex_26.Def_WagerFairDiv_Model
import Definitions.hex_83.hex_c4.Def_WagerFairDiv_AllocationProperties
import Definitions.hex_e9.hex_4b.Def_WagerFairDiv_WageringProperties
import Definitions.hex_6d.hex_60.Def_WagerFairDiv_CorrespondingMechanisms
import Theorems.hex_84.hex_82.Thm_WagerFairDiv_toWager_valid
import Theorems.hex_0d.hex_ce.Thm_WagerFairDiv_toAlloc_valid
import Theorems.hex_84.hex_a8.Thm_WagerFairDiv_theorem_1
import Theorems.hex_d3.hex_0d.Thm_WagerFairDiv_theorem_2
import Theorems.hex_91.hex_76.Thm_WagerFairDiv_theorem_3

open WagerFairDiv

theorem solution (n m : ℕ) :
    ((∀ A : Mech n m, IsAllocMech A → IsWagerMech (toWager A) ∧ WeaklyBB (toWager A)) ∧
      (∀ B : Mech n m, IsWagerMech B → WeaklyBB B → IsAllocMech (toAlloc B)) ∧
      (∀ A : Mech n m, toAlloc (toWager A) = A) ∧
      (∀ B : Mech n m, toWager (toAlloc B) = B) ∧
      (∀ A B : Mech n m, Corresponding A B ↔
        ∀ (v : Profile n m) (e : PosVec n) (i : Fin n) (j : Fin m),
          A v e i j = B v e i j / e.total)) ∧
    (∀ A B : Mech n m, Corresponding A B →
      (AllocWeakIC A ↔ WagerWeakIC B) ∧ (AllocStrictIC A ↔ WagerStrictIC B)) ∧
    (∀ A B : Mech n m, Corresponding A B → AllocWeakIC A →
      (Proportional A ↔ IndivRational B)) ∧
    (∀ A B : Mech n m, IsAllocMech A → Corresponding A B →
      (ParetoOptimal A ↔ SideBetPO B ∧ BBOnSupport B)) := by
  -- E > 0 whenever some agent exists.
  have hpos : ∀ (e : PosVec n) (i : Fin n), 0 < e.total := fun e i =>
    Finset.sum_pos (fun j _ => e.2 j) ⟨i, Finset.mem_univ _⟩
  refine ⟨⟨fun A hA => toWager_valid A _ hA (fun _ _ _ _ => rfl),
    fun B hB hBB => toAlloc_valid _ B hB hBB (fun p w i j => ?_), fun A => ?_, fun B => ?_,
    fun A B => ⟨fun h v e i j => ?_, fun h p w i j => ?_⟩⟩,
    fun A B h => theorem_1 A B h, fun A B h hIC => theorem_2 A B h hIC,
    fun A B hA h => theorem_3 A B hA h⟩
  · simp only [toAlloc]; field_simp [(hpos w i).ne']
  · funext v e i j; simp only [toAlloc, toWager]; field_simp [(hpos e i).ne']
  · funext v e i j; simp only [toAlloc, toWager]; field_simp [(hpos e i).ne']
  · rw [h v e i j]; field_simp [(hpos e i).ne']
  · rw [h p w i j]; field_simp [(hpos w i).ne']
