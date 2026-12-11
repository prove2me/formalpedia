-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_5_1_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T15:42:17.267589+00:00
-- url     : https://prove2.me/submissions/dbbfd5e8-3696-49e8-b5f3-c978ec6d40ed

import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_1a.hex_48.Def_RamanujanLostNotebook_PartI_ch04_ch04C
import Definitions.hex_49.hex_e4.Def_RamanujanLostNotebook_PartI_ch04_ch04FiniteDenTerm
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_59.hex_b0.Def_RNotes_P2M_PartI_entry_4_5_1_aux
import Theorems.hex_8f.hex_8e.Thm_RamanujanLostNotebook_PartI_entry_4_5_1_a
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_5_1_c`

Title: Unilateral representation, component 3.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.5.1, p. 121, eq. (4.5.3).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes

set_option maxHeartbeats 1000000

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
set_option maxHeartbeats 1000000
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    ch04C q ≠ 0 ∧ (∀ n : ℕ, qPoch (q ^ 3) (q ^ 5) (n + 1) ≠ 0) ∧
    Summable (fun n : ℕ => ch04AlternatingTerm 15 7 0 q (n : ℤ) * (1 + q ^ (8 * n + 4))) ∧ Summable (fun n : ℕ => ch04AlternatingTerm 15 13 2 q (n : ℤ) * (1 + q ^ (2 * n + 1))) ∧
    HasSum (ch04FiniteDenTerm 3 7 2 q)
      ((1 / 2 : ℂ) * (∑' n : ℕ, ch04AlternatingTerm 15 7 0 q (n : ℤ) * (1 + q ^ (8 * n + 4))) +
      (1 / 2 : ℂ) * (∑' n : ℕ, ch04AlternatingTerm 15 13 2 q (n : ℤ) * (1 + q ^ (2 * n + 1))) - eulerF (q ^ 5) / (2 * ch04C q)) := by
  obtain ⟨hC, hPoch, hS1, hPoch3, hS2, hA⟩ := entry_4_5_1_a q hq
  have hT1 : Summable (fun n : ℕ => ch04AlternatingTerm 15 7 0 q (n : ℤ) * (1 + q ^ (8 * n + 4))) :=
    e451_C6a q hq
  have hT2 : Summable (fun n : ℕ => ch04AlternatingTerm 15 13 2 q (n : ℤ) * (1 + q ^ (2 * n + 1))) :=
    e451_C6b q hq
  have hsum : (∑' n : ℕ, ch04FiniteDenTerm 2 3 0 q n) + (∑' n : ℕ, ch04FiniteDenTerm 3 7 2 q n) =
      (∑' n : ℕ, ch04AlternatingTerm 15 7 0 q (n : ℤ) * (1 + q ^ (8 * n + 4))) +
      (∑' n : ℕ, ch04AlternatingTerm 15 13 2 q (n : ℤ) * (1 + q ^ (2 * n + 1))) := by
    simpa [e451_T1, e451_T2] using e451_C7 q hq
  have hmain : HasSum (ch04FiniteDenTerm 3 7 2 q)
      ((1 / 2 : ℂ) * (∑' n : ℕ, ch04AlternatingTerm 15 7 0 q (n : ℤ) * (1 + q ^ (8 * n + 4))) +
      (1 / 2 : ℂ) * (∑' n : ℕ, ch04AlternatingTerm 15 13 2 q (n : ℤ) * (1 + q ^ (2 * n + 1))) - eulerF (q ^ 5) / (2 * ch04C q)) := by
    apply hS2.hasSum_iff.mpr
    have hfdiv : eulerF (q ^ 5) / (2 * ch04C q) = (eulerF (q ^ 5) / ch04C q) / 2 := by
      field_simp [hC]
    rw [hfdiv]
    calc
      (∑' n : ℕ, ch04FiniteDenTerm 3 7 2 q n)
          = ((∑' n : ℕ, ch04FiniteDenTerm 2 3 0 q n) + (∑' n : ℕ, ch04FiniteDenTerm 3 7 2 q n) -
             ((∑' n : ℕ, ch04FiniteDenTerm 2 3 0 q n) - (∑' n : ℕ, ch04FiniteDenTerm 3 7 2 q n))) / 2 := by ring
      _ = ((∑' n : ℕ, ch04AlternatingTerm 15 7 0 q (n : ℤ) * (1 + q ^ (8 * n + 4))) +
             (∑' n : ℕ, ch04AlternatingTerm 15 13 2 q (n : ℤ) * (1 + q ^ (2 * n + 1))) -
             (eulerF (q ^ 5) / ch04C q)) / 2 := by rw [hsum, hA]
      _ = (1 / 2 : ℂ) * (∑' n : ℕ, ch04AlternatingTerm 15 7 0 q (n : ℤ) * (1 + q ^ (8 * n + 4))) +
             (1 / 2 : ℂ) * (∑' n : ℕ, ch04AlternatingTerm 15 13 2 q (n : ℤ) * (1 + q ^ (2 * n + 1))) -
             (eulerF (q ^ 5) / ch04C q) / 2 := by ring
  exact ⟨hC, hPoch3, hT1, hT2, hmain⟩
