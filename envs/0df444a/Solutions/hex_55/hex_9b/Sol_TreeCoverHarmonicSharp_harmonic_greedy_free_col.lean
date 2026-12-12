-- Prove2me | solution 1 for TreeCoverHarmonicSharp.harmonic_greedy_free_col
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:06:07.449894+00:00
-- url     : https://prove2.me/submissions/4c3f303f-9d32-413b-ad8a-c2152ce77ccf

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9
import Theorems.hex_73.hex_f6.Thm_TreeCoverHarmonicSharp_hasElem_iff

open TreeCoverHarmonicSharp

theorem solution : ∀ (n base : Nat) (used : List Nat),
    used.length < n → ∃ c : Nat, base ≤ c ∧ c < base + n ∧ c ∉ used := by
  intro n
  induction n with
  | zero =>
    intro base used hlen
    omega
  | succ k ih =>
    intro base used hlen
    match hmem : hasElem base used with
    | true =>
      have hmemP : base ∈ used := (hasElem_iff base used).mp hmem
      let rest := used.filter (fun x => decide (x ≠ base))
      have hlen_lt : rest.length < used.length := by
        have haux : ∀ (xs : List Nat), base ∈ xs → (xs.filter (fun x => decide (x ≠ base))).length < xs.length := by
          intro xs
          induction xs with
          | nil => intro h; cases h
          | cons y ys ihy =>
            intro h
            simp only [List.filter_cons]
            by_cases hyb : y = base
            · subst hyb
              have hdec : decide (y ≠ y) = false := decide_eq_false (fun h => h rfl)
              rw [hdec]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hle := List.length_filter_le (fun x => decide (x ≠ y)) ys
              simp only [List.length_cons]
              omega
            · have hdec : decide (y ≠ base) = true := decide_eq_true hyb
              rw [hdec]
              simp only [↓reduceIte, List.length_cons]
              have hin : base ∈ ys := by
                cases h with
                | head => exact absurd rfl hyb
                | tail _ ht => exact ht
              have hlt := ihy hin
              omega
        exact haux used hmemP
      have hrest : rest.length < k := by omega
      rcases ih (base + 1) rest hrest with ⟨c, hlo, hhi, hnot⟩
      refine ⟨c, by omega, by omega, ?_⟩
      intro hc_in
      apply hnot
      dsimp [rest]
      rw [List.mem_filter]
      exact ⟨hc_in, decide_eq_true (by omega)⟩
    | false =>
      have hnotmem : base ∉ used := fun h => by
        have ht := (hasElem_iff base used).mpr h
        rw [hmem] at ht; cases ht
      exact ⟨base, Nat.le_refl base, by omega, hnotmem⟩
