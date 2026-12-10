-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_3_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T02:49:03.801304+00:00
-- url     : https://prove2.me/submissions/4ee45f95-1b64-4fbe-9e46-0fb41468ef34

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_69.hex_f5.Def_RNotes_P2M_PartI_entry_9_3_4_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_3_4`

Title: Square product numerator and false theta.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.3.4, p. 229, eq. (9.3.7).
Follows from: Entry 9.3.3 and the `h = 2` Heine transformation
(`RNotes.PartII.Chapter01.Heine.transformation_crossMultiplied`) at
`(a,b,c,q,t) = (p²,p²,-p⁴,p²,p²)`, the standard Heine transformation
(`RNotes.PartII.Chapter01.StandardHeine.transformation_crossMultiplied`) at
`(-p,p,p²,p²,p²)`, for a square root `p` of the parameter `q`.
-/
namespace RamanujanLostNotebook.PartI

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((((qPoch q (q ^ 2) n) ^ 2) * (q ^ n)) / (qPoch (-q) q ((2 * n) + 1)))) ∧
    Summable (fun n : ℕ => (((-1 : ℂ) ^ n) * (q ^ ((n * n) + n)))) ∧
    (∑' n : ℕ, ((((qPoch q (q ^ 2) n) ^ 2) * (q ^ n)) / (qPoch (-q) q ((2 * n) + 1)))) = (∑' n : ℕ, (((-1 : ℂ) ^ n) * (q ^ ((n * n) + n)))) := by
  change Summable (e934L q) ∧ Summable (e934R q) ∧
    (∑' n : ℕ, e934L q n) = (∑' n : ℕ, e934R q n)
  by_cases hq0 : q = 0
  · subst q
    have hL0 : (fun n : ℕ => e934L 0 n) = fun n : ℕ => if n = 0 then 1 else 0 := by
      funext n
      by_cases hn : n = 0
      · subst n
        simp [e934L, qPoch]
      · rw [if_neg hn]
        simp [e934L, qPoch, zero_pow hn]
    have hR0 : (fun n : ℕ => e934R 0 n) = fun n : ℕ => if n = 0 then 1 else 0 := by
      funext n
      by_cases hn : n = 0
      · subst n
        simp [e934R]
      · rw [if_neg hn]
        have hz : n*n+n ≠ 0 := by nlinarith [Nat.pos_of_ne_zero hn]
        simp [e934R, zero_pow hz]
    have hs : Summable (fun n : ℕ => if n = 0 then (1:ℂ) else 0) := by
      have hshift : Summable (fun n : ℕ => (if n + 1 = 0 then (1:ℂ) else 0)) := by
        simp
      exact (summable_nat_add_iff 1).mp hshift
    refine ⟨?_, ?_, ?_⟩
    · change Summable (fun n : ℕ => e934L 0 n); rw [hL0]; exact hs
    · change Summable (fun n : ℕ => e934R 0 n); rw [hR0]; exact hs
    · change (∑' n, e934L 0 n) = (∑' n, e934R 0 n); rw [hL0, hR0]
  · obtain ⟨p, hp⟩ := IsAlgClosed.exists_pow_nat_eq q (n := 2) two_pos
    have hpq : ‖p‖ < 1 := by
      have hp2 : ‖p^2‖ < 1 := by rw [hp]; exact hq
      rw [norm_pow] at hp2
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg p) two_ne_zero).mp hp2
    have hp0 : p ≠ 0 := by
      rintro rfl
      apply hq0
      rw [← hp]
      norm_num
    obtain ⟨hX, hR, hXR⟩ := e934_main p hpq hp0
    have hRterm : ∀ n : ℕ, (-1:ℂ)^n * p^(2*n*(n+1)) = e934R q n := by
      intro n
      simp only [e934R]
      rw [← hp]
      rw [show (p^2)^(n*n+n) = p^(2*n*(n+1)) by rw [← pow_mul]; congr 1; ring]
    have hLterm : ∀ n : ℕ, e934X p n = e934L q n := by
      intro n
      simp only [e934L, e934X]
      rw [← hp]
      rw [show (p^2)^2 = p^4 by ring, show (p^2)^n = p^(2*n) by rw [pow_mul]]
    refine ⟨hX.congr hLterm, hR.congr hRterm, ?_⟩
    rw [← tsum_congr hLterm, ← tsum_congr hRterm]
    exact hXR

