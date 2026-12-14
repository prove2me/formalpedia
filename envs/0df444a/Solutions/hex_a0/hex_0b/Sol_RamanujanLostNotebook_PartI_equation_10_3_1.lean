-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_10_3_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:34:22.646915+00:00
-- url     : https://prove2.me/submissions/c050bb80-832c-45f8-a09a-4485ca27bf61

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Theorems.hex_2c.hex_2b.Thm_RamanujanLostNotebook_PartI_equation_10_1_1
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_9f.hex_bf.Def_RNotes_P2M_PartI_equation_10_3_2_aux
import Theorems.hex_3d.hex_4a.Thm_RamanujanLostNotebook_PartI_equation_10_3_2
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_9f.hex_bf.Def_RNotes_P2M_PartI_equation_10_3_2_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_10_3_1`

Title: Logarithmic asymptotic of the first series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.3, p. 247, eq. (10.3.1).
Follows from: `equation_10_3_2` (asymptotic of the product form) together with the
Rogers--Ramanujan identity `equation_10_1_1` identifying `rrG` with that product form.
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  : Filter.Tendsto
    (fun q : ℝ => (1 - q) * Real.log (rrG (q : ℂ)).re)
    (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)) (nhds (Real.pi ^ 2 / 15)) := by
  refine Filter.Tendsto.congr' ?_ equation_10_3_2
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq0 : 0 < q := hq.1
  have hq1 : q < 1 := hq.2
  have hnq : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  obtain ⟨hfin, h1, h4, hs⟩ := equation_10_1_1 (q : ℂ) hnq
  have hrrG : rrG (q : ℂ) =
      1 / (qPochInf ((q : ℂ) ^ 1) ((q : ℂ) ^ 5) *
        qPochInf ((q : ℂ) ^ 4) ((q : ℂ) ^ 5)) := hs.tsum_eq
  rw [hrrG, pow_one]
