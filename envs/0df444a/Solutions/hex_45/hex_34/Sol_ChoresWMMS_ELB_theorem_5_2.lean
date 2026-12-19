-- Prove2me | solution 1 for ChoresWMMS.ELB.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:05:43.326705+00:00
-- url     : https://prove2.me/submissions/f8a1ea66-3f4c-48fc-989b-ea3c1abccefc

import Theorems.hex_41.hex_43.Thm_ChoresWMMS_ELB_ratio_lower_bound
import Theorems.hex_77.hex_c1.Thm_ChoresWMMS_ELB_ratio_upper_bound

open Finset ChoresWMMS ChoresWMMS.ELB

theorem solution (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] (hK : t + 1 ≤ K) :
    Fintype.card (Node K) = 2 ^ K - 1 ∧
    (inst t K).Valid ∧
    (∀ x h : Node K, 0 < (inst t K).v x h) ∧
    (∀ x h h' : Node K, (h.1 : ℕ) ≤ (h'.1 : ℕ) → (inst t K).v x h' ≤ (inst t K).v x h) ∧
    q t * K / (K + t - 1) ≤ sInf {β : ℝ | ∃ A : Node K → Node K, IsApproxWMMS (inst t K) β A} ∧
    sInf {β : ℝ | ∃ A : Node K → Node K, IsApproxWMMS (inst t K) β A} ≤ g t ^ (t - 1) := by
  have hcard : Fintype.card (Node K) = 2 ^ K - 1 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun a => 2 ^ a) K, Nat.geomSum_eq (le_refl 2)]
    simp
  have hupper := ratio_upper_bound t ht K hK
  have hne : {β : ℝ | ∃ A : Node K → Node K, IsApproxWMMS (inst t K) β A}.Nonempty := by
    obtain ⟨A, hA⟩ := hupper; exact ⟨_, A, hA⟩
  have hbdd : BddBelow {β : ℝ | ∃ A : Node K → Node K, IsApproxWMMS (inst t K) β A} := by
    refine ⟨q t * K / (K + t - 1), ?_⟩
    rintro β ⟨A, hA⟩; exact ratio_lower_bound t ht K β A hA
  refine ⟨hcard, ⟨fun x => ?_, fun x h => ?_⟩, fun x h => ?_, fun x h h' hhh => ?_, ?_, ?_⟩
  · show 0 < weight t x
    unfold weight g
    have : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    split_ifs <;> positivity
  · show 0 ≤ cost x h
    unfold cost; positivity
  · show 0 < cost x h
    unfold cost; positivity
  · show cost x h' ≤ cost x h
    unfold cost
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (max_le_max le_rfl hhh)
  · apply le_csInf hne
    rintro β ⟨A, hA⟩; exact ratio_lower_bound t ht K β A hA
  · obtain ⟨A, hA⟩ := hupper
    exact csInf_le hbdd ⟨A, hA⟩
