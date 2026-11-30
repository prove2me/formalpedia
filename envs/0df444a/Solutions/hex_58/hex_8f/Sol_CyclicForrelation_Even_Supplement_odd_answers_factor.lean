-- Prove2me | solution 1 for CyclicForrelation.Even.Supplement.odd_answers_factor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:37:11.425761+00:00
-- url     : https://prove2.me/submissions/41221ffd-d6eb-4b6d-b2e2-8d55023ef8bf

import Definitions.hex_ab.hex_90.Def_CyclicForrelation_Even_Supplement_quadraticCap

namespace CyclicForrelation.Even.Supplement.Aux_OAF
open CyclicForrelation.Even CyclicForrelation.Even.Supplement

/-- Project the odd query list to the even queries (indices < 2m). -/
def oddProject {n m : ℕ} (L : List (Fin (2 * m + 1) × Cube n)) : List (Fin (2 * m) × Cube n) :=
  L.filterMap (fun p => if h : p.1.val < 2 * m then some (⟨p.1.val, h⟩, p.2) else none)

/-- Rebuild the odd answers from the even answers. -/
def oddRebuild {n m : ℕ} : List (Fin (2 * m + 1) × Cube n) → List Bool → List Bool
  | [], _ => []
  | p :: L, a =>
    if p.1.val < 2 * m then
      Bool.xor (if p.1.val = 0 ∨ p.1.val + 1 = 2 * m then quadraticBit p.2 else false)
        (a.headD false) :: oddRebuild L a.tail
    else capLast n p.2 :: oddRebuild L a

theorem rebuild_eq {n m : ℕ} (g : OracleTuple n (2 * m)) :
    ∀ L : List (Fin (2 * m + 1) × Cube n),
      L.map (fun p => oddLift g p.1 p.2) = oddRebuild L ((oddProject L).map (fun p => g p.1 p.2))
  | [] => rfl
  | p :: L => by
    have ih := rebuild_eq g L
    by_cases h : p.1.val < 2 * m
    · have hp : oddProject (p :: L) = (⟨p.1.val, h⟩, p.2) :: oddProject L := by
        unfold oddProject; rw [List.filterMap_cons, dif_pos h]
      rw [hp, List.map_cons, List.map_cons, ih]
      simp only [oddRebuild, if_pos h, List.headD_cons, List.tail_cons]
      congr 1
      simp only [oddLift, dif_pos h]
      split_ifs <;> simp
    · have hp : oddProject (p :: L) = oddProject L := by
        unfold oddProject; rw [List.filterMap_cons, dif_neg h]
      rw [hp, List.map_cons, ih]
      simp only [oddRebuild, if_neg h]
      congr 1
      simp only [oddLift, dif_neg h]

theorem project_length {n m : ℕ} (L : List (Fin (2 * m + 1) × Cube n)) :
    (oddProject L).length ≤ L.length := List.length_filterMap_le _ _

end CyclicForrelation.Even.Supplement.Aux_OAF

open CyclicForrelation.Even CyclicForrelation.Even.Supplement
  CyclicForrelation.Even.Supplement.Aux_OAF

theorem solution (n m : ℕ) (L : List (Fin (2 * m + 1) × Cube n)) :
    ∃ (L' : List (Fin (2 * m) × Cube n)) (h : List Bool → List Bool), L'.length ≤ L.length ∧
      ∀ (t : Fin (m - 1) → Cube n) (A : Fin (m - 1) → Cube n → Bool) (B : Cube n → Bool),
        L.map (fun p => oddPlantedTuple t A B p.1 p.2) =
          h (L'.map (fun p => plantedTuple t A B p.1 p.2)) :=
  ⟨oddProject L, oddRebuild L, project_length L, fun t A B => rebuild_eq (plantedTuple t A B) L⟩
