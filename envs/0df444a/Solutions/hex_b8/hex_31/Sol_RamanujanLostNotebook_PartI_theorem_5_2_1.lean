-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_5_2_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T19:23:09.477673+00:00
-- url     : https://prove2.me/submissions/e4469af0-14ab-419d-8485-db0e1148b583

import Definitions.hex_90.hex_bd.Def_RNotes_PartI_Chapter05_Entry_5_2_1_d2
import Definitions.hex_48.hex_c9.Def_RamanujanLostNotebook_PartI_ch05_ch05Continuants
import Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch05_ch05P
import Definitions.hex_d4.hex_91.Def_RamanujanLostNotebook_PartI_ch05_ch05Q
import Definitions.hex_d1.hex_21.Def_RNotes_PartI_Chapter05_Entry_5_2_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_5_2_1`

Title: Sum of complementary continuants at a primitive root.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Theorem 5.2.1, p. 127, Theorem 5.2.1.
Follows from: only in part, from `RNotes.PartI.Chapter05.Entry_5_2_1.trace_root`. The private lemma `trace_root` (m>0, IsPrimitiveRoot q m) proves gTrace (fun j => a*q^j) 0 m = 1, i.e. (first entry of gRun on (1,0)) + (second entry of gRun on (0,1)) = P_{m-1}(a) + Q_m(a) = 1; it is used as `htrace` in `limit_eval`. This is the node's mathematics but in private, matrix-run form, not an exported P/Q statement. Confidence medium.
Difference: rnote lemma is `private` (not exported) and phrased with the auxiliary `gRun/gTrace` over polynomials; the identification with P_{m-1}+Q_m is made inside `limit_eval` (via `gRun_first`, `run_bridge`, `bp_eq_PQ`) but not stated as a theorem.
Difference: rnote P/Q are `Entry_5_2_1/StrictCF.P (numer a q)` = cfP with b0 = 0; platform `ch05P 0 (fun k => a*q^(k-1)) (fun _ => 1)`: same recurrence (unchecked in Lean).
Difference: A bridge would need to export a theorem `P (numer a q) (m-1) + Q (numer a q) m = 1`; the pieces are present.
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter05.ContinuedFractionDefs

private theorem ch05_bridge (a b : ℕ → ℂ) (n : ℕ) :
    ch05Continuants 0 a b n =
      (((gpq a b n).1, (gpq a b (n + 1)).1),
       ((gpq a b n).2, (gpq a b (n + 1)).2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ch05Continuants, ih]
    simp only [gpq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter05.ContinuedFractionDefs
theorem solution (m : ℕ) (hm : 0 < m) (a q : ℂ) (hq : IsPrimitiveRoot q m) :
    ch05P 0 (fun k => a * q ^ (k - 1)) (fun _ => 1) (m - 1) +
      ch05Q 0 (fun k => a * q ^ (k - 1)) (fun _ => 1) m = 1 := by
  unfold ch05P ch05Q
  rw [ch05_bridge, ch05_bridge]
  exact RNotes.PartI.Chapter05.Entry_5_2_1.complementary_continuants m q a hq hm
