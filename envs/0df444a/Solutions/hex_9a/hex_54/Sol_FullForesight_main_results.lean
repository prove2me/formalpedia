-- Prove2me | solution 1 for FullForesight.main_results
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T00:24:04.605267+00:00
-- url     : https://prove2.me/submissions/23cc2b5d-d38a-4c4b-a60c-8d62e2c5fb76

import Mathlib
import Definitions.hex_c0.hex_42.Def_FullForesight_Randomized_Constants
import Definitions.hex_4e.hex_0b.Def_FullForesight_Randomized_Model
import Definitions.hex_f6.hex_60.Def_FullForesight_Randomized_Coverage
import Definitions.hex_b7.hex_9d.Def_FullForesight_Deterministic_Model
import Theorems.hex_f2.hex_d3.Thm_FullForesight_Randomized_theorem_2
import Theorems.hex_ca.hex_96.Thm_FullForesight_Randomized_main_result_1
import Theorems.hex_5c.hex_94.Thm_FullForesight_Deterministic_main_result_2

open FullForesight.Randomized FullForesight.Deterministic

namespace FullForesight

theorem _root_.solution :
    (((1 / 2 : ℝ) < xiStar ∧ xiStar < 1 ∧ Psi xiStar = 0 ∧
        (∀ ξ ∈ Set.Ioo (1 / 2 : ℝ) 1, Psi ξ = 0 → ξ = xiStar) ∧
        |xiStar - 0.7942| < 0.00005) ∧
      (∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∀ (n k : ℕ) (f : Finset (Fin n) → ℝ), IsInstance k f →
          ∃ L : TrajLaw n, L.Valid k ∧ L.Consistent (c / ε ^ 2) ∧
            L.Approx f k (xiStar - ε)) ∧
      (∀ C α : ℝ, xiStar < α →
        ∃ (n k : ℕ) (s : Fin n → Finset ℕ), 1 ≤ k ∧
          ∀ L : TrajLaw n, L.Valid k → L.Consistent C → ¬ L.Approx (coverage s) k α)) ∧
    ((∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∀ (n k : ℕ) (f : Finset (Fin n) → ℝ), IsInstance k f →
          ∃ A : Fin (n + 1) → Finset (Fin n), IsValid A k ∧
            IsConsistent A (c / ε ^ 3 * Real.log (1 / ε)) ∧ IsApprox A f k (3 / 4 - ε)) ∧
      (∀ C α : ℝ, 3 / 4 < α →
        ∃ (n k : ℕ) (s : Fin n → Finset ℕ), 1 ≤ k ∧
          ∀ A : Fin (n + 1) → Finset (Fin n), IsValid A k → IsConsistent A C →
            ¬ IsApprox A (coverage s) k α)) := by
  first
  | exact ⟨⟨⟨((FullForesight.Randomized.main_result_1).1).1, ⟨(((FullForesight.Randomized.main_result_1).1).2).1, ⟨((((FullForesight.Randomized.main_result_1).1).2).2).1, ⟨(((((FullForesight.Randomized.main_result_1).1).2).2).2).1, (((((FullForesight.Randomized.main_result_1).1).2).2).2).2⟩⟩⟩⟩, ⟨FullForesight.Randomized.theorem_2, (fun C α => (fun hh1 => ((((FullForesight.Randomized.main_result_1).2).2 C α) hh1)))⟩⟩, ⟨(FullForesight.Deterministic.main_result_2).1, (fun C α => (fun hh2 => (((FullForesight.Deterministic.main_result_2).2 C α) hh2)))⟩⟩
  | (intros; exact ⟨⟨⟨((FullForesight.Randomized.main_result_1).1).1, ⟨(((FullForesight.Randomized.main_result_1).1).2).1, ⟨((((FullForesight.Randomized.main_result_1).1).2).2).1, ⟨(((((FullForesight.Randomized.main_result_1).1).2).2).2).1, (((((FullForesight.Randomized.main_result_1).1).2).2).2).2⟩⟩⟩⟩, ⟨FullForesight.Randomized.theorem_2, (fun C α => (fun hh1 => ((((FullForesight.Randomized.main_result_1).2).2 C α) hh1)))⟩⟩, ⟨(FullForesight.Deterministic.main_result_2).1, (fun C α => (fun hh2 => (((FullForesight.Deterministic.main_result_2).2 C α) hh2)))⟩⟩)
  | (apply FullForesight.Deterministic.main_result_2 <;> first | assumption | infer_instance)

end FullForesight
