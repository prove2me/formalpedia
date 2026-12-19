-- Prove2me | solution 1 for cert246Data.nilStep_single_row_sound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:43:58.357217+00:00
-- url     : https://prove2.me/submissions/f61bf9b6-cae6-4713-85dd-767014279d43

import Definitions.hex_10.hex_cd.Def_PG246_Arithmetic
open cert246Data

theorem solution (cs cm cw mask ps pm pw prevMask sig erase fact level : ℕ)
    (curr prev : Lean.RArray ℕ) (s t : ℕ) (hst : s ≤ t)
    (h : nilStepTreesCheck cs cm cw mask ps pm pw prevMask sig erase fact level
      curr prev t (t+1) (t * (t+1) / 2) = true)
    (ha : nilActive level (sigCount (sigField sig s) + sigCount (sigField sig t)) = true) :
    treeAt cs cm cw mask curr (triIdx s t) =
      nilTreeEntry sig erase fact level ps pm pw prevMask prev s t := by
  let base := t * (t+1) / 2
  let active (j : ℕ) := nilActive level (sigCount (sigField sig j) + sigCount (sigField sig t))
  let value (j : ℕ) := nilTreeEntry sig erase fact level ps pm pw prevMask prev j t
  let read (i : ℕ) := treeAt cs cm cw mask curr i
  let scan : ℕ → ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ _ => true)
    (fun _ recRow j i => Bool.rec (recRow j.succ i.succ)
      (Bool.rec false (recRow j.succ i.succ) (Nat.beq (read i) (value j))) (active j))
  unfold nilStepTreesCheck at h
  have one : Nat.sub (t+1) t = 1 := by change (t+1)-t = 1; omega
  rw [one] at h
  change scan (t+1) 0 base = true at h
  have aux (n j i : ℕ) (hj : j ≤ s) (hn : s < j+n) (hi : i = base+j)
      (ok : scan n j i = true) : read (base+s) = value s := by
    induction n generalizing j i with
    | zero => omega
    | succ n ih =>
      change Bool.rec (scan n j.succ i.succ)
        (Bool.rec false (scan n j.succ i.succ) (Nat.beq (read i) (value j))) (active j) = true at ok
      cases hjact : active j with
      | false =>
        have ne : j ≠ s := by intro e; subst j; exact Bool.false_ne_true (hjact.symm.trans ha)
        rw [hjact] at ok
        exact ih _ _ (by omega) (by omega) (by omega) ok
      | true =>
        rw [hjact] at ok
        cases heq : Nat.beq (read i) (value j) with
        | false => rw [heq] at ok; contradiction
        | true =>
          rw [heq] at ok
          by_cases e : j = s
          · subst j; subst i; exact Nat.eq_of_beq_eq_true heq
          · exact ih _ _ (by omega) (by omega) (by omega) ok
  have ht : Nat.ble t.succ s = false := by
    cases e : Nat.ble t.succ s with
    | false => rfl
    | true => have := Nat.le_of_ble_eq_true e; omega
  unfold triIdx
  rw [ht]
  exact aux (t+1) 0 base (by omega) (by omega) rfl h
