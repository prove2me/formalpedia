-- Prove2me | solution 1 for MusicStreaming.Core.dividend_game
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:01:41.418155+00:00
-- url     : https://prove2.me/submissions/bc228ad0-f648-4018-a0ad-bc857582b144

import Mathlib
import Definitions.hex_c1.hex_64.Def_MusicStreaming_Core_Setting
import Definitions.hex_9b.hex_e2.Def_MusicStreaming_Core_Harsanyi

open scoped BigOperators

private theorem coalition_coefficient {α : Type*} [DecidableEq α]
    (R L : Finset α) :
    (∑ S ∈ R.powerset, (-1 : ℝ) ^ (R.card - S.card) *
      (if L ⊆ S then 1 else 0)) = if L = R then 1 else 0 := by
  classical
  by_cases hLR : L ⊆ R
  · have hbij :
        (∑ S ∈ R.powerset.filter (fun S => L ⊆ S),
          (-1 : ℝ) ^ (R.card - S.card)) =
        ∑ U ∈ (R \ L).powerset, (-1 : ℝ) ^ U.card := by
      refine Finset.sum_bij' (fun S _ => R \ S) (fun U _ => R \ U)
        ?_ ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSR, hLS⟩ := Finset.mem_filter.mp hS
        apply Finset.mem_powerset.mpr
        intro i hi
        obtain ⟨hiR, hiS⟩ := Finset.mem_sdiff.mp hi
        exact Finset.mem_sdiff.mpr ⟨hiR, fun hiL => hiS (hLS hiL)⟩
      · intro U hU
        have hUL := Finset.mem_powerset.mp hU
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
        intro i hiL
        refine Finset.mem_sdiff.mpr ⟨hLR hiL, ?_⟩
        intro hiU
        exact (Finset.mem_sdiff.mp (hUL hiU)).2 hiL
      · intro S hS
        exact Finset.sdiff_sdiff_eq_self
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
      · intro U hU
        exact Finset.sdiff_sdiff_eq_self
          ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset)
      · intro S hS
        rw [Finset.card_sdiff_of_subset
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)]
    have halt : (∑ U ∈ (R \ L).powerset, (-1 : ℝ) ^ U.card) =
        (0 : ℝ) ^ (R \ L).card := by
      have hprod := Finset.prod_one_add (f := fun _ : α => (-1 : ℝ)) (R \ L)
      simpa only [add_neg_cancel, Finset.prod_const] using hprod.symm
    calc
      (∑ S ∈ R.powerset, (-1 : ℝ) ^ (R.card - S.card) *
          (if L ⊆ S then 1 else 0)) =
          ∑ S ∈ R.powerset.filter (fun S => L ⊆ S),
            (-1 : ℝ) ^ (R.card - S.card) := by
              rw [Finset.sum_filter]
              simp only [mul_ite, mul_one, mul_zero]
      _ = ∑ U ∈ (R \ L).powerset, (-1 : ℝ) ^ U.card := hbij
      _ = (0 : ℝ) ^ (R \ L).card := halt
      _ = if L = R then 1 else 0 := by
        by_cases h : L = R
        · subst L
          simp
        · have hne : R \ L ≠ ∅ := by
            intro hz
            exact h (Finset.Subset.antisymm hLR
              (Finset.sdiff_eq_empty_iff_subset.mp hz))
          have hc : (R \ L).card ≠ 0 := by
            intro hz
            exact hne (Finset.card_eq_zero.mp hz)
          simp [h, hc]
  · have hne : L ≠ R := by
      intro h
      subst L
      exact hLR (Finset.Subset.refl R)
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro S hS
    have hLS : ¬ L ⊆ S := by
      intro h
      exact hLR (h.trans (Finset.mem_powerset.mp hS))
    simp [hLS]

theorem solution {n : ℕ} (t : MusicStreaming.Axioms.Problem n)
    (R : Finset (Fin n)) (hR : R.Nonempty) :
    MusicStreaming.Core.dividend (MusicStreaming.Core.game t) R =
        ((t.support.filter (fun j => MusicStreaming.Axioms.listened t j = R)).card : ℝ) ∧
      0 ≤ MusicStreaming.Core.dividend (MusicStreaming.Core.game t) R := by
  classical
  have heq : MusicStreaming.Core.dividend (MusicStreaming.Core.game t) R =
      ((t.support.filter (fun j => MusicStreaming.Axioms.listened t j = R)).card : ℝ) := by
    unfold MusicStreaming.Core.dividend MusicStreaming.Core.game
    simp_rw [Finset.natCast_card_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ =>
      coalition_coefficient R (MusicStreaming.Axioms.listened t j))
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Nat.cast_nonneg _
