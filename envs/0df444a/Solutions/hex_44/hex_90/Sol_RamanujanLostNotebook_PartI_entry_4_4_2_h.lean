-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_4_2_h
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:13:41.724066+00:00
-- url     : https://prove2.me/submissions/8b4d8bac-3049-4b61-b849-90bbebc8b001

import Definitions.hex_2c.hex_c9.Def_RamanujanLostNotebook_PartI_ch04_ch04QuadraticLambertTerm
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Theorems.hex_09.hex_6a.Thm_RamanujanLostNotebook_PartI_entry_3_2_2_a
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Theorems.hex_22.hex_07.Thm_RamanujanLostNotebook_PartI_entry_3_2_2_b
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Theorems.hex_3d.hex_d4.Thm_RamanujanLostNotebook_PartI_entry_4_4_2_d
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_e1.hex_9f.Def_RNotes_P2M_PartI_entry_4_4_2_h_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_4_2_h`

Title: Product-weighted H(q)²/G(q) as a Lambert series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.4.2, p. 119, eq. (4.4.14).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    rrG q ≠ 0 ∧ rrH q ≠ 0 ∧
    HasSum (ch04QuadraticLambertTerm 2 q) (eulerF (q ^ 5) ^ 2 * (rrH q ^ 2 / rrG q)) := by
  have hG := entry_3_2_2_a q hq
  have hH := entry_3_2_2_b q hq
  refine ⟨?_, ?_, ?_⟩
  · rw [hG.2.2.2.2.2]
    exact div_ne_zero one_ne_zero hG.2.1
  · rw [hH.2.2.2.2.2]
    exact div_ne_zero one_ne_zero hH.2.1
  have hL := (entry_4_4_2_d q hq hq0).2.2
  have hB2 := e442h_B2 q hq hq0
  have hQ := e442h_bilateral q hq hq0
  rw [← hB2] at hQ
  rw [hL.tsum_eq] at hQ
  exact hQ
