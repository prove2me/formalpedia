-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_6_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:04:03.482381+00:00
-- url     : https://prove2.me/submissions/63341788-4adb-453d-b346-75743a720dc3

import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_6d.hex_e7.Def_RamanujanLostNotebook_PartI_ch15_ch15U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_c7.hex_dd.Def_RNotes_PartI_Chapter15_Entry_15_6_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_6_1`

Title: A single constant for the fifth-power fraction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.6.1, p. 342, eq. (15.6.1).
Follows from: `RNotes.PartI.Chapter15.Entry_15_6_1.entry_15_6_1 : RNotes.PartI.Chapter15.entry_15_6_1`, statement def `RNotes.PartI.Chapter15.entry_15_6_1` (one constant `C` for all `0 < q < 1`, as in the node).
Difference: the node adds two `IntervalIntegrable` conjuncts inside `∀ q`; rnote proves them only as private lemmas (`I1_integrable`, `I2_integrable`), so they must be reproved.
Difference: integrand and prefactor forms: rnote `f t ^ 8 / f (t ^ 5) ^ 4 / Real.rpow t (3/2)`, `((u q) ^ 5)⁻¹`, `(1 / (2 * √q)) * f q ^ 3 / f (q ^ 5) ^ 3` versus node `ch15F t ^ 8 / (ch15F (t ^ 5) ^ 4 * Real.rpow t (3 / 2))`, `1 / ch15U q ^ 5`, `ch15F q ^ 3 / (2 * √q * ch15F (q ^ 5) ^ 3)`.
Difference: rnote `f`, `u`, `mu` (Chapter 15 statement layer) versus platform `ch15F`, `ch15U`, `ch15Mu`: same formulas up to cast placement (rnote casts `q ^ 5`, platform raises `(q : ℂ)` to the power).
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    ∃ c : ℝ, ∀ q : ℝ, 0 < q → q < 1 →
      IntervalIntegrable (fun t : ℝ => ch15F t ^ 8 / (ch15F (t ^ 5) ^ 4 * Real.rpow t (3 / 2 : ℝ))) volume q 1 ∧ IntervalIntegrable (fun t : ℝ => ch15F (t ^ 5) ^ 8 / ch15F t ^ 4 * Real.sqrt t) volume 0 q ∧
      ch15U q ^ 5 + 1 / ch15U q ^ 5 =
        ch15F q ^ 3 / (2 * Real.sqrt q * ch15F (q ^ 5) ^ 3) *
          (c + (∫ t in q..1, ch15F t ^ 8 / (ch15F (t ^ 5) ^ 4 * Real.rpow t (3 / 2 : ℝ))) + 125 * (∫ t in 0..q, ch15F (t ^ 5) ^ 8 / ch15F t ^ 4 * Real.sqrt t)) := by
  have hF (x : ℝ) : ch15F x = RNotes.PartI.Chapter15.f x := rfl
  have hP (a b : ℂ) : qPochInf a b = RNotes.qPochhammerInfinity a b := rfl
  have hU (x : ℝ) : ch15U x = RNotes.PartI.Chapter15.u x := by
    simp only [ch15U, RNotes.PartI.Chapter15.u, hP, Complex.ofReal_pow]
  have hs := RNotes.PartI.Chapter15.Entry_15_6_1.entry_15_6_1
  unfold RNotes.PartI.Chapter15.entry_15_6_1 at hs
  obtain ⟨c, hc⟩ := hs
  refine ⟨c, ?_⟩
  intro q h0 h1
  have hq : RNotes.PartI.Chapter15.domain q := ⟨h0, h1⟩
  obtain ⟨hi1, hi2⟩ :=
    RNotes.PartI.Chapter15.Entry_15_6_1.entry_15_6_1_integrability q hq
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hF] using hi1
  · simpa only [hF] using hi2
  · have he := hc q hq
    have hp :
        (1 / (2 * Real.sqrt q)) * RNotes.PartI.Chapter15.f q ^ 3 /
          RNotes.PartI.Chapter15.f (q ^ 5) ^ 3 =
        RNotes.PartI.Chapter15.f q ^ 3 /
          (2 * Real.sqrt q * RNotes.PartI.Chapter15.f (q ^ 5) ^ 3) := by
      rw [mul_comm (1 / (2 * Real.sqrt q)) (RNotes.PartI.Chapter15.f q ^ 3),
        ← mul_div_assoc, mul_one, div_div]
    rw [hp] at he
    simpa only [hF, hU, one_div, div_div] using he
