-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_4_8
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T06:55:55.736893+00:00
-- url     : https://prove2.me/submissions/e105e18c-8afc-4e69-97d0-fbbf2bc2228d

import Definitions.hex_be.hex_24.Def_RamanujanLostNotebook_PartI_ch09_ch09G
import Definitions.hex_6e.hex_1b.Def_RamanujanLostNotebook_PartI_ch09_ch09GTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_df.hex_32.Def_RNotes_P2M_PartI_entry_9_4_8_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_4_8`

Title: Odd Euler product times pentagonal false theta.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.4.8, p. 235, eq. (9.4.16).
Follows from: the auxiliary iteration in `entry_9_4_8_aux`: `G` and `H` satisfy the same
q-difference equation, their difference vanishes at `t = -1`, and both evaluate at `-1` to the
two sides of the entry.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((q ^ (((n + 1) ^ 2) + (2 * (n + 1)))) / ((qPoch (q ^ 2) (q ^ 2) n) * (1 - (q ^ (4 * (n + 1))))))) ∧
    Multipliable (fun k : ℕ => 1 - (-q) * (q ^ 2) ^ k) ∧
    Summable (ch09GTerm q 1) ∧
    (1 + (2 * (∑' n : ℕ, ((q ^ (((n + 1) ^ 2) + (2 * (n + 1)))) / ((qPoch (q ^ 2) (q ^ 2) n) * (1 - (q ^ (4 * (n + 1))))))))) = ((qPochInf (-q) (q ^ 2)) * (ch09G q 1)) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hGsum := e948G_neg_one_summable q hq
  have hG := e948G_neg_one q hq
  have hH := e948H_neg_one q hq
  have hD := e948D_zero q hq
  have h1 : Summable (fun n : ℕ =>
      q^(((n+1)^2)+2*(n+1)) / (qPoch (q^2) (q^2) n * (1 - q^(4*(n+1))))) := by
    have hshift : Summable (fun n : ℕ => 2 * e948c q (n+1) / (1 + q^(2*(n+1)))) :=
      (summable_nat_add_iff 1).mpr hGsum
    have hhalf := hshift.mul_left (1/2)
    refine hhalf.congr (fun n => ?_)
    rw [e948_gterm_neg_one q hq n]
    ring
  have h2 : Multipliable (fun k : ℕ => 1 - (-q) * (q^2)^k) := by
    have hm := (RNotes.qPochhammer_converges (-q) (q^2) hq2).multipliable
    refine hm.congr (fun k => ?_)
    simp [RNotes.qPochhammerFactor]
  obtain ⟨-, h3, -⟩ := entry_9_4_3 q hq
  refine ⟨h1, h2, h3, ?_⟩
  have hGH : e948G q (-1) = e948H q (-1) := by
    have hz := hD
    unfold e948D at hz
    exact sub_eq_zero.mp hz
  rw [hG, hH] at hGH
  exact hGH
