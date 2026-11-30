-- Prove2me | solution 1 for E607.main_result
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:55:23.16756+00:00
-- url     : https://prove2.me/submissions/cf52eca2-6860-460c-a3a5-610ee0f370be

module
public import Mathlib
public import Definitions.hex_ea.hex_de.Def_Erdos607_Solution
public import Theorems.hex_6e.hex_5c.Thm_E607_reduction_le

set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open E607
public section
namespace E607
theorem _root_.solution
    (hCPR : ∃ c2 > (0 : ℝ), ∀ n : ℕ, 2 ≤ n → (pbdProfileSets n).card < Real.exp (c2 * Real.sqrt (n : ℝ))) :
    ∃ c2 > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
      Set.ncard { S | ∃ P : Finset (ℝ × ℝ), P.card = n ∧ S = A P }
      < Real.exp (c2 * Real.sqrt (n : ℝ)) := by
  obtain ⟨c2, hc2, hbound⟩ := hCPR
  refine ⟨c2, hc2, fun n hn2 => ?_⟩
  have hset : { S | ∃ P : Finset (ℝ × ℝ), P.card = n ∧ S = A P } = achievable n := by
    ext S
    simp [achievable]
  have h1 : Set.ncard { S | ∃ P : Finset (ℝ × ℝ), P.card = n ∧ S = A P } = (achievable n).ncard := by
    simp [hset]
  have h2 : (achievable n).ncard ≤ (pbdProfileSets n).card := reduction_le n
  have h3 : (pbdProfileSets n).card < Real.exp (c2 * Real.sqrt (n : ℝ)) := hbound n hn2
  have h4 : (achievable n).ncard < Real.exp (c2 * Real.sqrt (n : ℝ)) := by
    have h2' : (↑(achievable n).ncard : ℝ) ≤ (↑(pbdProfileSets n).card : ℝ) := by
      exact_mod_cast h2
    exact lt_of_le_of_lt h2' h3
  simpa [h1] using h4
end E607
