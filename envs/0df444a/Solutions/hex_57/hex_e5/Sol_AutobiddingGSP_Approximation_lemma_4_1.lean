-- Prove2me | solution 1 for AutobiddingGSP.Approximation.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:28.49728+00:00
-- url     : https://prove2.me/submissions/c41fd607-684e-499b-828a-c46ca569dbc6

import Mathlib
import Definitions.hex_eb.hex_6d.Def_AutobiddingGSP_Approximation_Insertion

open AutobiddingGSP AutobiddingGSP.Approximation

private theorem residual_nonneg {p : ℕ} (y : Fin p → ℝ) (n : ℕ) :
    0 ≤ residual y n := by
  cases n with
  | zero => exact zero_le_one
  | succ n =>
    rw [Approximation.residual]
    exact sub_nonneg.mpr (min_le_left _ _)

private theorem residual_antitone {p : ℕ} {y : Fin p → ℝ} (hy : ∀ i, 0 ≤ y i) :
    Antitone (residual y) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [Approximation.residual]
  refine sub_le_self _ (le_min (residual_nonneg y n) ?_)
  split
  · exact hy _
  · exact le_rfl

-- An upward-closed bid condition holds precisely on the initial segment of its count.
private theorem lt_count_iff {p : ℕ} {prev d : Fin p → ℝ}
    (hd : IsDescRearrangement prev d) (q : ℝ → Prop) [DecidablePred q]
    (hq : ∀ x z, x ≤ z → q x → q z) (j : Fin p) :
    j.val < (Finset.univ.filter (fun i => q (prev i))).card ↔ q (d j) := by
  obtain ⟨ha, σ, hσ⟩ := hd
  have hc : (Finset.univ.filter (fun i => q (d i))).card =
      (Finset.univ.filter (fun i => q (prev i))).card := by
    apply Finset.card_equiv σ
    intro i
    simp [hσ]
  rw [← hc]
  exact Fin.lt_card_filter_univ_iff_apply_of_imp (j := j) (fun i => q (d i))
    (fun i k hki => hq _ _ (ha hki))

theorem solution {p : ℕ} (prev : Fin p → ℝ) (β : ℝ) (d : Fin p → ℝ)
    (hd : IsDescRearrangement prev d) (y : Fin p → ℝ) :
    ((∀ j, 0 ≤ y j ∧ y j ≤ 1) → (∀ r, 0 ≤ insertProb y r) ∧ ∑ r, insertProb y r = 1) ∧
    ((∀ j, y j ∈ Hset (β - d j)) →
      ∀ r : Fin (p + 1), 0 < insertProb y r → IsLegal prev β r.val) := by
  constructor
  · intro hy
    constructor
    · intro r
      unfold insertProb
      split
      · exact le_min (residual_nonneg y _) (hy _).1
      · exact residual_nonneg y _
    · have step (i : Fin p) :
          insertProb y i.castSucc = residual y i.val - residual y (i.val + 1) := by
        simp [insertProb, Approximation.residual, i.isLt]
      rw [Fin.sum_univ_castSucc]
      simp_rw [step]
      rw [Fin.sum_univ_eq_sum_range (fun i => residual y i - residual y (i + 1)),
        Finset.sum_range_sub']
      simp [Approximation.residual, insertProb]
  · intro hy r hr
    have hrp : r.val ≤ p := Nat.le_of_lt_succ r.isLt
    constructor
    · by_contra! h
      have hlp : lowPos prev β ≤ p := by
        simpa [lowPos] using Finset.card_filter_le Finset.univ (fun i => β < prev i)
      let j : Fin p := ⟨r.val, h.trans_le hlp⟩
      have hb : β < d j :=
        (lt_count_iff hd (fun z => β < z) (fun _ _ hx hz => hz.trans_le hx) j).mp h
      have hz : y j = 0 := by
        simpa [Hset, sub_neg.mpr hb] using hy j
      rw [insertProb, dif_pos j.isLt] at hr
      exact (not_lt_of_ge ((min_le_right _ _).trans hz.le)) hr
    · by_contra! h
      let j : Fin p := ⟨highPos prev β, h.trans_le hrp⟩
      have hb : d j < β := by
        apply lt_of_not_ge
        intro hge
        exact (lt_irrefl j.val)
          ((lt_count_iff hd (fun z => β ≤ z) (fun _ _ hx hz => hz.trans hx) j).mpr hge)
      have hone : y j = 1 := by
        have hp := sub_pos.mpr hb
        simpa only [Hset, if_neg (not_lt_of_ge hp.le), if_neg hp.ne',
          Set.mem_singleton_iff] using hy j
      have ha : Antitone (residual y) := by
        apply residual_antitone
        intro i
        have hi := hy i
        unfold Hset at hi
        split_ifs at hi
        · exact (Set.mem_singleton_iff.mp hi).ge
        · exact hi.1
        · exact zero_le_one.trans (Set.mem_singleton_iff.mp hi).ge
      have hle : residual y j.val ≤ 1 := ha (Nat.zero_le j.val)
      have hz : residual y (j.val + 1) = 0 := by
        rw [Approximation.residual, dif_pos j.isLt, hone, min_eq_left hle, sub_self]
      have hpos : 0 < residual y r.val := by
        unfold insertProb at hr
        split at hr
        · exact hr.trans_le (min_le_left _ _)
        · exact hr.trans_le (ha hrp)
      exact (not_lt_of_ge ((ha (show j.val + 1 ≤ r.val from h)).trans hz.le)) hpos
