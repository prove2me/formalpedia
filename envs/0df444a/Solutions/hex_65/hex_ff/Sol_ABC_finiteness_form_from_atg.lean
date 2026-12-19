-- Prove2me | solution 1 for ABC.finiteness_form_from_atg
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-19T10:09:14.565516+00:00
-- url     : https://prove2.me/submissions/fbfbc6f9-968b-4c9a-93a5-c7fc619e7a0e

import Theorems.hex_51.hex_74.Thm_OAI_NumberTheory_ABC_abc
import Definitions.hex_ea.hex_79.Def_radicalDM

/-! Candidate proof of the abc mission goal statement (the finiteness form).

Goal card: `ABC_Conjecture` (Prove2.me theorem id bdbf649d), whose preamble carries an inline
`def radicalDM`, which breaks the verifier scaffolding for every submission.  The statement is
reproduced here in a card with a clean preamble.

Donor: the ATG card `OAI.NumberTheory.ABC.abc` (theorem id 51745373, Proved), whose statement is
the same finiteness form in the ATG radical notation.  The only bridge is
`radicalDM n = OAI.NumberTheory.ABC.radical n`, which holds by definitional unfolding.
-/

theorem solution (ε : ℝ) (hε : 0 < ε) :
    {abc : ℕ × ℕ × ℕ |
        0 < abc.1 ∧ 0 < abc.2.1 ∧ 0 < abc.2.2 ∧
        ({abc.1, abc.2.1, abc.2.2} : Set ℕ).Pairwise Nat.Coprime ∧
        abc.1 + abc.2.1 = abc.2.2 ∧
        (radicalDM (abc.1 * abc.2.1 * abc.2.2) : ℝ) ^ (1 + ε) < abc.2.2}.Finite := by
  have hrad : ∀ n : ℕ, OAI.NumberTheory.ABC.radical n = radicalDM n := by
    intro n
    rfl
  simpa only [hrad] using OAI.NumberTheory.ABC.abc ε hε
