-- Prove2me | solution 2 for SunflowerBehrendV2.sumShellCounts_eq_length
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:20:31.794187+00:00
-- url     : https://prove2.me/submissions/06bc8d2a-eb7f-4c33-bb82-f6e99db04930

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {α : Type} (shell : α → Nat) (xs : List α) (K : Nat)
    (hbound : ∀ x ∈ xs, shell x ≤ K) :
    sumShellCounts shell xs K = xs.length := by
  induction xs with
  | nil =>
      induction K with
      | zero => rfl
      | succ k ihk => simp [sumShellCounts, shellCount, ihk]
  | cons a rest ih =>
      have ha : shell a ≤ K := hbound a (List.mem_cons_self ..)
      have hrest := ih (fun x hx => hbound x (List.mem_cons_of_mem a hx))
      have hstep : ∀ M : Nat, sumShellCounts shell (a :: rest) M =
          sumShellCounts shell rest M + (if shell a ≤ M then 1 else 0) := by
        intro M
        induction M with
        | zero =>
            simp only [sumShellCounts, shellCount, List.filter_cons]
            by_cases h0 : shell a = 0
            · simp [h0]
            · have hle0 : ¬ (shell a ≤ 0) := by omega
              simp [h0, hle0]
        | succ m ihm =>
            simp only [sumShellCounts, ihm, shellCount, List.filter_cons]
            by_cases hm : shell a = m + 1
            · have h1 : ¬ (shell a ≤ m) := by omega
              have h2 : shell a ≤ m + 1 := by omega
              simp only [decide_eq_true hm, ite_true, h1, ite_false, h2, List.length_cons]
              omega
            · by_cases hle : shell a ≤ m
              · have h2 : shell a ≤ m + 1 := by omega
                simp only [decide_eq_false hm, Bool.false_eq_true, ite_false, hle, ite_true, h2]
                omega
              · have h2 : ¬ (shell a ≤ m + 1) := by omega
                simp only [decide_eq_false hm, Bool.false_eq_true, ite_false, hle, h2]
                omega
      rw [hstep K, hrest]
      simp [ha, List.length_cons]
