-- Prove2me | solution 1 for MixedPB.proposition_4_converse_fails
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:37:51.631486+00:00
-- url     : https://prove2.me/submissions/d838cb75-0c62-4a37-ba3b-fbe8223565f5

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

namespace MixedPB
namespace Prop4Strict

noncomputable def cst (k : ℕ) : Fin (k + 1) → ℝ :=
  fun p => if p.val < k then 1 / (2 * k) else 2

/-- One voter approving `k` cheap projects (cost `1/(2k)`) and one project of cost `2`;
budget `1`. -/
noncomputable def I0 (k : ℕ) (hk : 1 ≤ k) : Instance 1 (Fin (k + 1)) where
  budget := 1
  approvals := fun _ => Finset.univ
  cost := cst k
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by
    intro p; unfold cst; split_ifs
    · have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    · norm_num
  support_nonempty := by intro p; exact ⟨0, by simp⟩

end Prop4Strict
end MixedPB

open MixedPB MixedPB.Prop4Strict in
theorem solution (k : ℕ) (hk : 1 ≤ k) :
    ∃ (I : Instance 1 (Fin (k + 1))) (Pstar : Finset (Fin (k + 1))),
      EJRk I 1 k Pstar ∧ ¬ EJRPlusK I 1 k Pstar := by
  refine ⟨I0 k hk, ∅, ?_, ?_⟩
  · rintro N' T ⟨hne, -, hcost⟩
    right
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, hi, {Fin.last k}, by simp [I0], by simp; omega, ?_⟩
    have hcard : (N'.card : ℝ) ≤ 1 := by
      have := Finset.card_le_univ N'
      simp at this
      exact_mod_cast this
    have hB : (I0 k hk).budget = 1 := rfl
    rw [hB] at hcost
    have hlast : costSet (I0 k hk) {Fin.last k} = 2 := by
      simp [costSet, I0, cst]
    rw [hlast, show costSatisfaction (I0 k hk) i ∅ = 0 by simp [costSatisfaction, costSet]]
    simp only [one_mul, Nat.cast_one, div_one] at hcost
    linarith
  · intro h
    set Q : Finset (Fin (k + 1)) := Finset.univ.filter (fun p => p.val < k) with hQdef
    have hQcard : Q.card = k := by
      rw [hQdef, Fin.card_filter_val_lt]; omega
    obtain ⟨i, -, hlt⟩ := h {0} (by simp) Q
      (by intro q _; simp [commonApproved, I0]) hQcard
    have hQc : costSet (I0 k hk) Q = 1 / 2 := by
      have hterm : ∀ p ∈ Q, (I0 k hk).cost p = 1 / (2 * k) := by
        intro p hp
        rw [hQdef, Finset.mem_filter] at hp
        simp [I0, cst, hp.2]
      rw [costSet, Finset.sum_congr rfl hterm, Finset.sum_const, hQcard, nsmul_eq_mul]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    rw [hQc] at hlt
    simp [costSatisfaction, costSet, I0] at hlt
    linarith
