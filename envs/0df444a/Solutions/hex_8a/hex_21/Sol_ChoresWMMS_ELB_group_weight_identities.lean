-- Prove2me | solution 1 for ChoresWMMS.ELB.group_weight_identities
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:01:36.036269+00:00
-- url     : https://prove2.me/submissions/373356de-1ca3-4281-9f5f-611d1c54a7ff

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

open Finset ChoresWMMS.ELB

namespace ChoresWMMS.GWI

noncomputable def F (t : ℕ) (a : ℕ) : ℝ := if a = 0 then (t : ℝ) else g t ^ (a - 1)

lemma range_sum (t : ℕ) (ht : 1 ≤ t) : ∀ j : ℕ, 1 ≤ j → ∑ a ∈ range j, F t a = t * g t ^ (j - 1) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp [F]
    · rw [sum_range_succ, ih hpos]
      have hjne : j ≠ 0 := by omega
      simp only [F, hjne, if_false]
      have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
      have hg : (t : ℝ) * g t = t + 1 := by unfold g; field_simp
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel, show k + 1 + 1 - 1 = k + 1 by omega, pow_succ]
      have e : (t : ℝ) * (g t ^ k * g t) = g t ^ k * (t * g t) := by ring
      rw [e, hg]; ring

end ChoresWMMS.GWI

open ChoresWMMS.GWI

theorem solution (t : ℕ) (ht : 1 ≤ t) (K : ℕ) (j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    ∑ x ∈ univ.filter (fun x : Node K => (x.1 : ℕ) < j), weight t x = t * g t ^ (j - 1) ∧
      (univ.filter (fun x : Node K => (x.1 : ℕ) < j)).card = 2 ^ j - 1 := by
  have hw : ∀ x : Node K, (2:ℝ) ^ (x.1 : ℕ) * weight t x = F t x.1 := by
    intro x
    unfold weight F
    split_ifs with h
    · rw [h]; simp
    · field_simp
  constructor
  · rw [sum_filter, Fintype.sum_sigma]
    have : ∀ a : Fin K, (∑ p : Fin (2 ^ (a : ℕ)),
        (if ((⟨a, p⟩ : Node K).1 : ℕ) < j then weight t (⟨a, p⟩ : Node K) else 0)) =
        if (a : ℕ) < j then F t a else 0 := by
      intro a
      split_ifs with ha
      · have hc : ∀ p : Fin (2 ^ (a : ℕ)), weight t (⟨a, p⟩ : Node K) =
            weight t (⟨a, ⟨0, by positivity⟩⟩ : Node K) := fun p => rfl
        simp only [hc]
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        exact hw ⟨a, ⟨0, by positivity⟩⟩
      · simp
    rw [Fintype.sum_congr _ _ this, Fin.sum_univ_eq_sum_range (fun a => if a < j then F t a else 0),
      ← sum_filter]
    have hr : (range K).filter (fun a => a < j) = range j := by
      ext a; simp only [mem_filter, mem_range]; omega
    rw [hr]
    exact range_sum t ht j hj1
  · rw [card_eq_sum_ones, sum_filter, Fintype.sum_sigma]
    have : ∀ a : Fin K, (∑ p : Fin (2 ^ (a : ℕ)),
        (if ((⟨a, p⟩ : Node K).1 : ℕ) < j then 1 else 0)) = if (a : ℕ) < j then 2 ^ (a : ℕ) else 0 := by
      intro a
      split_ifs with ha <;> simp
    rw [Fintype.sum_congr _ _ this, Fin.sum_univ_eq_sum_range (fun a => if a < j then 2 ^ a else 0),
      ← sum_filter]
    have hr : (range K).filter (fun a => a < j) = range j := by
      ext a; simp only [mem_filter, mem_range]; omega
    rw [hr, Nat.geomSum_eq (le_refl 2)]
    simp
