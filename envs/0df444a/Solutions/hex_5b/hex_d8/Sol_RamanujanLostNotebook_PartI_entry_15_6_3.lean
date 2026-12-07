-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_6_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:09:07.982177+00:00
-- url     : https://prove2.me/submissions/0fe283ae-aa4e-49df-9f69-00f41991697f

import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_69.hex_99.Def_RamanujanLostNotebook_PartI_ch15_ch15Mu
import Definitions.hex_6d.hex_e7.Def_RamanujanLostNotebook_PartI_ch15_ch15U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_1f.hex_19.Def_RNotes_PartI_Chapter15_Entry_15_6_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_6_3`

Title: The integral corresponding to U plus its reciprocal.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.6.3, p. 347, eq. (15.6.24).
Follows from: `RNotes.PartI.Chapter15.Entry_15_6_3.entry_15_6_3 : RNotes.PartI.Chapter15.entry_15_6_3`, statement def `RNotes.PartI.Chapter15.entry_15_6_3` (one constant `C` for all `0 < q < 1`, as in the node).
Difference: the node adds two `IntervalIntegrable` conjuncts inside `∀ q`; rnote proves them only as private lemmas (`A_integrable`, `B_integrable`), so they must be reproved.
Difference: rnote writes `(u q)⁻¹`, the node `1 / ch15U q`.
Difference: rnote `f`, `u`, `mu` (Chapter 15 statement layer) versus platform `ch15F`, `ch15U`, `ch15Mu`: same formulas up to cast placement (rnote casts `q ^ 5`, platform raises `(q : ℂ)` to the power).
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI

private theorem entry1563_f_eq : ch15F = RNotes.PartI.Chapter15.f := by
  rfl

private theorem entry1563_mu_eq : ch15Mu = RNotes.PartI.Chapter15.mu := by
  funext t
  simp only [ch15Mu, RNotes.PartI.Chapter15.mu, entry1563_f_eq]

private theorem entry1563_u_eq : ch15U = RNotes.PartI.Chapter15.u := by
  funext t
  simp only [ch15U, RNotes.PartI.Chapter15.u, qPochInf,
    RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor, Complex.ofReal_pow]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    ∃ c : ℝ, ∀ q : ℝ, 0 < q → q < 1 →
      IntervalIntegrable (fun t : ℝ => Real.rpow (ch15Mu t) (3 / 2 : ℝ) * ch15F t ^ 5 / (t * ch15F (t ^ 5))) volume 0 q ∧ IntervalIntegrable (fun t : ℝ => Real.rpow (ch15Mu t) (-1 / 2 : ℝ) * ch15F t ^ 5 / (t * ch15F (t ^ 5))) volume q 1 ∧
      ch15U q + 1 / ch15U q =
        1 / (10 * Real.sqrt (ch15Mu q)) *
          (c + 5 * (∫ t in 0..q, Real.rpow (ch15Mu t) (3 / 2 : ℝ) * ch15F t ^ 5 / (t * ch15F (t ^ 5))) + (∫ t in q..1, Real.rpow (ch15Mu t) (-1 / 2 : ℝ) * ch15F t ^ 5 / (t * ch15F (t ^ 5)))) := by
  have h := RNotes.PartI.Chapter15.Entry_15_6_3.entry_15_6_3
  unfold RNotes.PartI.Chapter15.entry_15_6_3 at h
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  intro q hq0 hq1
  have hq : RNotes.PartI.Chapter15.domain q := ⟨hq0, hq1⟩
  have hi := RNotes.PartI.Chapter15.Entry_15_6_3.entry_15_6_3_integrable hq
  simp only [entry1563_f_eq, entry1563_mu_eq, entry1563_u_eq]
  refine ⟨hi.1, hi.2, ?_⟩
  simpa only [one_div] using hc q hq
