-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_6_4_approximation
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:34:43.731932+00:00
-- url     : https://prove2.me/submissions/eedeb621-35e0-43a6-9ded-045e62104539

import Definitions.hex_b9.hex_be.Def_RamanujanLostNotebook_PartI_ch06_ch6ApproxG
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_4d.hex_d9.Def_RamanujanLostNotebook_PartI_ch06_ch6LeastZero
import Definitions.hex_34.hex_a8.Def_RamanujanLostNotebook_PartI_ch06_ch6RRDen
import Definitions.hex_90.hex_32.Def_RamanujanLostNotebook_PartI_ch06_ch6RRNum
import Definitions.hex_0e.hex_6b.Def_RamanujanLostNotebook_PartI_ch06_ch6Zero
import Definitions.hex_cf.hex_00.Def_RamanujanLostNotebook_PartI_ch06_ch6ZeroExpansion
import Theorems.hex_17.hex_43.Thm_RamanujanLostNotebook_PartI_entry_6_6_2
import Definitions.hex_99.hex_ac.Def_RNotes_P2M_PartI_ch6_rr_real_zero
import Theorems.hex_ec.hex_b6.Thm_RamanujanLostNotebook_PartI_entry_6_6_4_expansion
import Definitions.hex_99.hex_ac.Def_RNotes_P2M_PartI_ch6_rr_real_zero
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_6_4_approximation`

Title: Algebraic approximation to q₀.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.6.4, p. 168, eq. (6.6.11).
Follows from: entry_6_6_2 at N = 10 and entry_6_6_4_expansion, by the triangle inequality
(ch6GExpansion a - ch6ZeroExpansion a 10 = 97760/a^11).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ a : ℝ, A ≤ a →
      ch6LeastZero a (ch6Zero a) ∧ |ch6Zero a - ch6ApproxG a| ≤ C / a ^ 11 := by
  obtain ⟨A1, C1, hA1, hC1, hmain⟩ := entry_6_6_2
  obtain ⟨A2, C2, hA2, hC2, hexp⟩ := entry_6_6_4_expansion
  refine ⟨max A1 A2, C1 + C2 + 97760, le_trans hA1 (le_max_left _ _), by linarith, ?_⟩
  intro a ha
  have ha1 : A1 ≤ a := le_trans (le_max_left _ _) ha
  have ha2 : A2 ≤ a := le_trans (le_max_right _ _) ha
  have ha1' : 1 ≤ a := le_trans hA1 ha1
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha1'
  refine ⟨(hmain a ha1).1, ?_⟩
  have hz := (hmain a ha1).2 10 (by norm_num) (by norm_num)
  have hg := hexp a ha2
  have hdiff : ch6GExpansion a - ch6ZeroExpansion a 10 = 97760 / a^11 := by
    unfold ch6GExpansion ch6ZeroExpansion
    rw [Finset.sum_range_succ]
    have hget : ∀ j : ℕ, j < 10 →
        (([1, -1, 2, -6, 21, -79, 311, -1266, 5289, -22553, 97760] : List ℝ).getD j 0)
          = (([1, -1, 2, -6, 21, -79, 311, -1266, 5289, -22553, 97763] : List ℝ).getD j 0) := by
      intro j hj
      interval_cases j <;> rfl
    rw [show (∑ j ∈ Finset.range 10,
          (([1, -1, 2, -6, 21, -79, 311, -1266, 5289, -22553, 97760] : List ℝ).getD j 0) / a ^ (j + 1))
        = ∑ j ∈ Finset.range 10,
          (([1, -1, 2, -6, 21, -79, 311, -1266, 5289, -22553, 97763] : List ℝ).getD j 0) / a ^ (j + 1)
        from Finset.sum_congr rfl (fun j hj => by rw [hget j (Finset.mem_range.mp hj)])]
    norm_num
  have hZG : |ch6ZeroExpansion a 10 - ch6GExpansion a| = 97760 / a^11 := by
    have h : ch6ZeroExpansion a 10 - ch6GExpansion a = -(97760 / a^11) := by
      rw [← hdiff]; ring
    rw [h, abs_neg, abs_of_pos (div_pos (by norm_num) (pow_pos ha0 11))]
  have hpow : C2 / a^12 ≤ C2 / a^11 :=
    div_le_div_of_nonneg_left hC2.le (pow_pos ha0 _) (pow_le_pow_right₀ ha1' (by norm_num : (11:ℕ) ≤ 12))
  have htri := abs_sub_le (ch6Zero a) (ch6ZeroExpansion a 10) (ch6ApproxG a)
  have htri2 := abs_sub_le (ch6ZeroExpansion a 10) (ch6GExpansion a) (ch6ApproxG a)
  rw [hZG, abs_sub_comm (ch6GExpansion a) (ch6ApproxG a)] at htri2
  rw [add_div, add_div]
  linarith
