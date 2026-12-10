-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_3_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T00:19:50.429246+00:00
-- url     : https://prove2.me/submissions/249f0265-e86a-4f80-86ed-4e95b3780bbb

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_68.hex_66.Def_RNotes_P2M_PartI_entry_9_3_5_aux
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_3_5`

Title: Parameter series with moving product argument.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.3.5, p. 230, eq. (9.3.11).
Follows from: the finite q-binomial expansion of `(−a q^(n+1); q)_n` and the antidiagonal
double sum `Σ_{k,m} a^k q^(3k(k+1)/2) q^(m(k+1)) / ((q;q)_k (q;q)_m)`
(proved in `entry_9_3_5_aux`).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (a : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((qPoch ((-a) * (q ^ (n + 1))) q n) * (q ^ n)) / (qPoch q q n))) ∧
    Summable (fun n : ℕ => ((a ^ n) * (q ^ (((3 * n) * (n + 1)) / 2)))) ∧
    Multipliable (fun k : ℕ => 1 - q * q ^ k) ∧
    (∑' n : ℕ, (((qPoch ((-a) * (q ^ (n + 1))) q n) * (q ^ n)) / (qPoch q q n))) = ((∑' n : ℕ, ((a ^ n) * (q ^ (((3 * n) * (n + 1)) / 2)))) / (qPochInf q q)) := by
  have hK := e935K_summable q a hq
  have hL := e935_LHS_summable q a hq
  have hR := e935_RHS_summable q a hq
  have hm : Multipliable (fun k : ℕ => 1 - q * q^k) :=
    (RNotes.qPochhammer_converges q q hq).multipliable
  refine ⟨hL, hR, hm, ?_⟩
  calc
    (∑' n : ℕ, (((qPoch ((-a) * (q ^ (n + 1))) q n) * (q ^ n)) / (qPoch q q n)))
        = ∑' p : ℕ × ℕ, e935K q a p.1 p.2 := by
          rw [RNotes.PartII.Chapter01.Entry_1_7_3.tsum_prod_eq_tsum_antidiagonal
            (fun p : ℕ × ℕ => e935K q a p.1 p.2) hK]
          exact tsum_congr (e935_antidiagonal q a hq)
    _ = ∑' k : ℕ, ∑' m : ℕ, e935K q a k m := Summable.tsum_prod hK
    _ = ∑' k : ℕ, a^k * q^(3*k*(k+1)/2) / qPochInf q q :=
          tsum_congr (e935_row q a hq)
    _ = (∑' k : ℕ, a^k * q^(3*k*(k+1)/2)) / qPochInf q q := tsum_div_const
