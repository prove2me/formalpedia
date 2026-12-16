-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_6_4_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:32:53.075429+00:00
-- url     : https://prove2.me/submissions/6648899f-a32f-41cd-8ce9-91853b0a6155

import Definitions.hex_4e.hex_6a.Def_RamanujanLostNotebook_PartII_ch06_ch06PartialTheta
import Definitions.hex_29.hex_13.Def_RNotes_PartII_Chapter06_Entry_6_4_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_6_4_1`

Title: Cube-root filter 1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.4.1, p. 130.
Follows from: `RNotes.PartII.Chapter06.Entry_6_4_1.literalStatement_of_printedDomain`. Same identity: psi(a,q) + omega psi(a, omega q) + omega^2 psi(a, omega^2 q) = 0 for all complex a and |q|<1, omega = exp(2 pi i/3), proved by a cube-root-of-unity filter. rnote also proves the three summability facts (psiTerm_summable, psiTerm_summable_omega, psiTerm_summable_omega_sq), so all node conjuncts are covered.
Difference: Node uses ch06PartialTheta a q = sum a^n q^(n(n+1)/2); rnote's Entry_6_4_1.psi is the same series (psiTerm a q n = a^n q^(n(n+1)/2)).
-/
namespace RamanujanLostNotebook.PartII

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q a : ℂ) (hq : ‖q‖ < 1) :
    (Summable (fun k : ℕ => a ^ k * q ^ (k * (k + 1) / 2))) ∧
    (Summable (fun k : ℕ => a ^ k * ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) * q) ^ (k * (k + 1) / 2))) ∧
    (Summable (fun k : ℕ => a ^ k * (((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) ^ 2) * q) ^ (k * (k + 1) / 2))) ∧
    ((((ch06PartialTheta a q) + ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) * (ch06PartialTheta a ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) * q)))) + (((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) ^ 2) * (ch06PartialTheta a (((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) ^ 2) * q)))) = 0) := by
  have h0 : Summable (fun k : ℕ => RNotes.PartII.Chapter06.Entry_6_4_1.psiTerm a q k) :=
    RNotes.PartII.Chapter06.Entry_6_4_1.psiTerm_summable a q hq
  have h1 : Summable (fun k : ℕ => RNotes.PartII.Chapter06.Entry_6_4_1.psiTerm a
      (RNotes.PartII.Chapter06.Entry_6_4_1.omega * q) k) :=
    RNotes.PartII.Chapter06.Entry_6_4_1.psiTerm_summable_omega a q hq
  have h2 : Summable (fun k : ℕ => RNotes.PartII.Chapter06.Entry_6_4_1.psiTerm a
      (RNotes.PartII.Chapter06.Entry_6_4_1.omega ^ 2 * q) k) :=
    RNotes.PartII.Chapter06.Entry_6_4_1.psiTerm_summable_omega_sq a q hq
  have hid := RNotes.PartII.Chapter06.Entry_6_4_1.literalStatement_of_printedDomain a q hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [RNotes.PartII.Chapter06.Entry_6_4_1.psiTerm] using h0
  · simpa only [RNotes.PartII.Chapter06.Entry_6_4_1.psiTerm,
      RNotes.PartII.Chapter06.Entry_6_4_1.omega] using h1
  · simpa only [RNotes.PartII.Chapter06.Entry_6_4_1.psiTerm,
      RNotes.PartII.Chapter06.Entry_6_4_1.omega] using h2
  · simpa only [ch06PartialTheta, RNotes.PartII.Chapter06.Entry_6_4_1.literalStatement,
      RNotes.PartII.Chapter06.Entry_6_4_1.psi,
      RNotes.PartII.Chapter06.Entry_6_4_1.psiTerm,
      RNotes.PartII.Chapter06.Entry_6_4_1.omega] using hid
